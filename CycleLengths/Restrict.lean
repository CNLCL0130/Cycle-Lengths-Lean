import CycleLengths.StarPaths
namespace CycleLengths.Budget
open Finset Mesh
variable {P : Finset Row} {H J S : Row}

def total (S : Row) (P : Finset Row) := ∑ J ∈ P, credit S J

lemma credit_empty (S : Row) : credit S ∅ = 0 := by simp [credit,num]
lemma credit_le (S H : Row) : credit S H ≤ #H :=
  max_le (card_le_card inter_subset_left) (Nat.sub_le _ _)

lemma restrict (S : Row) (t : Tiling P H) (J : Row) (int : Interval J) :
    ∃ F, Tiling F (H ∩ J) ∧ #F ≤ #P ∧ total S P ≤ total S F + #(H \ J) := by
  let f := fun A : Row => A ∩ J
  have sep (A) (hA : A ∈ P) (B) (hB : B ∈ P) (ne : A ≠ B) :
      Disjoint (f A) (f B) := (t.dis hA hB ne).mono inter_subset_left inter_subset_left
  have dis : (P : Set Row).PairwiseDisjoint (fun A => A \ J) :=
    fun _ h _ g v => (t.dis h g v).mono sdiff_subset sdiff_subset
  have le : ∑ A ∈ P, #(A \ J) ≤ #(H \ J) := by
    rw [← card_biUnion dis]
    apply card_le_card
    intro x hx
    obtain ⟨A,hA,g⟩ := mem_biUnion.mp hx
    exact sdiff_subset_sdiff (t.sub hA) (Subset.refl _) g
  have eq : total S (P.image f) = ∑ A ∈ P, credit S (f A) := by
    apply sum_image_of_pairwise_eq_zero
    intro A hA B hB ne e
    have h := sep _ hA _ hB ne
    rw [← e,disjoint_self] at h
    rw [h];exact credit_empty _
  refine ⟨P.image f,⟨?_,?_,?_⟩,card_image_le,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨A,hA,g⟩ := mem_biUnion.mp hx
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
      exact inter_subset_inter (t.sub hB) (Subset.refl _) g
    intro hx
    obtain ⟨h,g⟩ := mem_inter.mp hx
    rw [← t.union] at h
    obtain ⟨A,hA,hx'⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hA,mem_inter.mpr ⟨hx',g⟩⟩
  · intro A h B g ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp g
    exact sep _ ha _ hb (fun e => ne (congrArg _ e))
  · intro A h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    obtain ⟨a,b,rfl⟩ := t.int B hB
    obtain ⟨c,d,rfl⟩ := int
    exact ⟨_,_,Ico_inter_Ico⟩
  rw [eq]
  apply le_trans _ (Nat.add_le_add_left le _)
  rw [← sum_add_distrib]
  exact sum_le_sum (fun A _ => by
    have h := trim S (show f A ⊆ A from inter_subset_left)
    rwa [show A \ f A = A \ J from sdiff_inter_self_left _ _] at h)

lemma crop {a b c d : ℕ} :
    #(Ico a b \ Ico c d) ≤ (c-a)+(b-d) := by
  have sub : Ico a b \ Ico c d ⊆ Ico a c ∪ Ico d b := by
    intro i hi
    simp only [mem_sdiff,mem_union,mem_Ico] at *
    omega
  have v := (card_le_card sub).trans (card_union_le _ _)
  rwa [Nat.card_Ico,Nat.card_Ico] at v

lemma trim_left {a b w : ℕ} (S : Row) (t : Tiling P (Ico a b)) :
    ∃ F, Tiling F (Ico (a+w) b) ∧ #F ≤ #P ∧ total S P ≤ total S F + w := by
  obtain ⟨F,f,c,h⟩ := restrict S t (Ico (a+w) b) ⟨_,_,rfl⟩
  rw [Ico_inter_Ico,max_eq_right (by omega),min_self] at f
  exact ⟨F,f,c,h.trans (Nat.add_le_add_left (crop.trans (by omega)) _)⟩

lemma singleton (int : Interval H) : Tiling {H} H :=
  ⟨by simp,by simp,fun _ h => (mem_singleton.mp h).symm ▸ int⟩
end CycleLengths.Budget
