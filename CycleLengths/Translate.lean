import CycleLengths.Iterate

namespace CycleLengths.Raise
open Finset Mesh
variable {P G : Finset Row} {X Y H : Row} {o n : ℕ}

def slide (o : ℕ) (H : Row) := H.image (o+·)

lemma slide_iff {x : ℕ} : x ∈ slide o H ↔ o ≤ x ∧ x-o ∈ H := by
  rw [slide,mem_image]
  constructor
  · rintro ⟨i,h,rfl⟩
    rw [Nat.add_sub_cancel_left]
    exact ⟨by omega,h⟩
  exact fun h => ⟨_,h.2,Nat.add_sub_of_le h.1⟩

lemma slide_mem {x : ℕ} : o+x ∈ slide o H ↔ x ∈ H := by
  rw [slide_iff,Nat.add_sub_cancel_left,and_iff_right (by omega)]

lemma slide_size (o : ℕ) (H : Row) : #(slide o H)=#H :=
  card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)

lemma slide_inj (o : ℕ) : Function.Injective (slide o) := by
  intro A B e
  ext x
  rw [← slide_mem (o:=o),e,slide_mem]

lemma slide_int (o : ℕ) (i : Interval H) : Interval (slide o H) := by
  obtain ⟨a,b,rfl⟩ := i
  refine ⟨o+a,o+b,?_⟩
  ext x
  rw [slide_iff,mem_Ico,mem_Ico]
  omega

lemma slide_tiling (t : Tiling P (range n)) (o : ℕ) :
    Tiling (P.image (slide o)) (Ico o (o+n)) := by
  constructor
  · ext x
    constructor
    · intro h
      obtain ⟨A,hA,h⟩ := mem_biUnion.mp h
      obtain ⟨J,hj,rfl⟩ := mem_image.mp hA
      obtain ⟨l,e⟩ := slide_iff.mp h
      have := mem_range.mp (t.sub hj e)
      rw [mem_Ico];omega
    intro h
    obtain ⟨l,u⟩ := mem_Ico.mp h
    have e : x-o ∈ range n := mem_range.mpr (by omega)
    rw [← t.union] at e
    obtain ⟨J,hj,hx⟩ := mem_biUnion.mp e
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hj,slide_iff.mpr ⟨l,hx⟩⟩
  · intro A ha B hb ne
    obtain ⟨J,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨K,hk,rfl⟩ := mem_image.mp hb
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (t.dis hj hk (fun e => ne (congrArg _ e))) (slide_iff.mp hx).2 (slide_iff.mp hy).2
  intro A ha
  obtain ⟨J,hj,rfl⟩ := mem_image.mp ha
  exact slide_int _ (t.int J hj)

lemma slide_credit (H : Row) (sub : slide o X ⊆ Y) :
    Budget.credit X H ≤ Budget.credit Y (slide o H) := by
  have a : Budget.num X H ≤ Budget.num Y (slide o H) := by
    unfold Budget.num
    rw [← slide_size o (H ∩ X)]
    apply card_le_card
    intro x hx
    obtain ⟨x,hxx,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v⟩ := mem_inter.mp hxx
    exact mem_inter.mpr ⟨slide_mem.mpr u,sub (slide_mem.mpr v)⟩
  obtain ⟨j,p,e⟩ := Budget.select X H
  let k := (o+j)%2
  have h : Budget.missing Y (slide o H) k ≤ Budget.missing X H j := by
    apply card_le_card_of_injOn (fun x => x-o)
    · intro x hx
      obtain ⟨g,r⟩ := mem_filter.mp hx
      obtain ⟨u,v⟩ := mem_sdiff.mp g
      obtain ⟨l,t⟩ := slide_iff.mp u
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨t,fun m => v (sub (slide_iff.mpr ⟨l,m⟩))⟩,?_⟩
      unfold k at r
      omega
    intro x hx y hy g
    have := (slide_iff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).1
    have := (slide_iff.mp (mem_sdiff.mp (mem_filter.mp hy).1).1).1
    dsimp at g
    omega
  have b : Budget.err Y (slide o H) ≤ Budget.err X H := by
    rw [e]
    apply le_trans _ h
    have : k=0 ∨ k=1 := by unfold k;omega
    rcases this with g|g <;> rw [g]
    · exact min_le_left _ _
    exact min_le_right _ _
  unfold Budget.credit
  rw [slide_size]
  omega

lemma slide_sum (P : Finset Row) (sub : slide o X ⊆ Y) :
    ∑ J ∈ P, Budget.credit X J ≤ ∑ J ∈ P.image (slide o), Budget.credit Y J := by
  rw [sum_image (slide_inj o).injOn]
  exact sum_le_sum (fun J _ => slide_credit J sub)
end CycleLengths.Raise
