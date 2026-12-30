import CycleLengths.IntervalSum

namespace CycleLengths.Budget
open Finset
abbrev Row := Finset ℕ
def part (S : Row) (j : ℕ) := S.filter fun i => i%2 = j
def missing (S H : Row) (j : ℕ) := #(part (H \ S) j)
def err (S H : Row) := min (missing S H 0) (missing S H 1)
def num (S H : Row) := #(H ∩ S)
def credit (S H : Row) := max (num S H) (#H-3*err S H)
variable {A B H S F : Row} {a b j : ℕ}

lemma select (S H : Row) : ∃ j < 2, err S H = missing S H j := by
  rcases le_total (missing S H 0) (missing S H 1) with e|e
  · exact ⟨0,by decide,min_eq_left e⟩
  exact ⟨1,by decide,min_eq_right e⟩

lemma split (S : Row) (dis : Disjoint A B) :
    credit S (A ∪ B) ≤ credit S A + credit S B := by
  have eq : num S (A ∪ B) = num S A + num S B := by
    unfold num
    rw [union_inter_distrib_right,card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)]
  have e (j : ℕ) : missing S (A ∪ B) j = missing S A j + missing S B j := by
    have sub : part ((A ∪ B) \ S) j = part (A \ S) j ∪ part (B \ S) j := by
      ext i
      simp only [part,mem_union,mem_filter,mem_sdiff]
      tauto
    have t (X : Row) : part (X \ S) j ⊆ X := (filter_subset _ _).trans sdiff_subset
    unfold missing
    rw [sub,card_union_of_disjoint (dis.mono (t _) (t _))]
  have g := card_union_of_disjoint dis
  unfold credit err
  rw [e,e]
  omega

lemma trim (S : Row) (sub : A ⊆ H) : credit S H ≤ credit S A + #(H \ A) := by
  have n : num S H ≤ num S A + #(H \ A) := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    by_cases e : i ∈ A
    · exact mem_union_left _ (mem_inter.mpr ⟨e,b⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨a,e⟩)
  have m (j) : missing S A j ≤ missing S H j := by
    apply card_le_card
    intro i hi
    obtain ⟨g,e⟩ := mem_filter.mp hi
    obtain ⟨a,b⟩ := mem_sdiff.mp g
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub a,b⟩,e⟩
  have := card_sdiff_add_card_eq_card sub
  have := m 0
  have := m 1
  unfold credit err
  omega

lemma parity_size (a b : ℕ) (hj : j<2) : #(Ico a b) ≤ 2*#(part (Ico a b) j)+2 := by
  let f := fun x : ℕ => if x%2=j then x else x+1
  let T := insert b (part (Ico a b) j)
  have sub (x) (hx : x ∈ Ico a b) : f x ∈ T := by
    obtain ⟨u,v⟩ := mem_Ico.mp hx
    simp only [T,part,mem_insert,mem_filter,mem_Ico,f]
    split <;> omega
  have bound (y : ℕ) (_ : y ∈ T) : #((Ico a b).filter fun x => f x = y) ≤ 2 := by
    apply le_trans _ (card_le_two (a:=y) (b:=y-1))
    apply card_le_card
    intro i hi
    have e := (mem_filter.mp hi).2
    simp only [mem_insert,mem_singleton]
    unfold f at e
    split at e <;> omega
  have := card_le_mul_card_image_of_maps_to sub 2 bound
  have : #T ≤ #(part (Ico a b) j)+1 := card_insert_le _ _
  omega

lemma tracking (sub : F ⊆ H ∩ S) (j : ℕ) :
    #(part H j) + #F ≤ num S H + missing S H j + #(part F j) := by
  let W := F \ part F j
  have keep : part H j ∪ W ⊆ (H ∩ S) ∪ part (H \ S) j := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨a,b⟩ := mem_filter.mp h
      by_cases e : x ∈ S
      · exact mem_union_left _ (mem_inter.mpr ⟨a,e⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,e⟩,b⟩)
    exact mem_union_left _ (sub (mem_sdiff.mp h).1)
  have dis : Disjoint (part H j) W := by
    apply disjoint_left.mpr
    intro x hx hw
    obtain ⟨a,b⟩ := mem_sdiff.mp hw
    exact b (mem_filter.mpr ⟨a,(mem_filter.mp hx).2⟩)
  have t := (card_le_card keep).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis] at t
  have v : #W + #(part F j) = #F := card_sdiff_add_card_eq_card (filter_subset _ _)
  unfold num missing
  omega

theorem surplus (S : Row) (a b : ℕ) :
    min (4*num S (Ico a b)) #(Ico a b) + 2*credit S (Ico a b) ≤ 6*num S (Ico a b)+6 := by
  obtain ⟨j,p,e⟩ := select S (Ico a b)
  have h := parity_size a b p
  have r := tracking (S:=S) (H:=Ico a b) (F:=∅) (empty_subset _) j
  simp only [part,filter_empty,card_empty] at r
  change #(part (Ico a b) j) + 0 ≤ _ at r
  unfold credit
  omega

lemma fourth (sub : F ⊆ Ico a b) (sp : ∀ x ∈ F, ∀ y ∈ F, x < y → x+3 ≤ y)
    (j : ℕ) : 4*#(part F j) ≤ #(Ico a b)+4 := by
  have le : #(part F j) ≤ #(range ((b-a)/4+1)) := by
    apply card_le_card_of_injOn (fun i => (i-a)/4)
    · intro i hi
      have := mem_Ico.mp (sub (mem_filter.mp hi).1)
      rw [mem_range]
      omega
    intro x hx y hy e
    obtain ⟨p,u⟩ := mem_filter.mp hx
    obtain ⟨q,v⟩ := mem_filter.mp hy
    have := (mem_Ico.mp (sub p)).1
    have := (mem_Ico.mp (sub q)).1
    have := sp x p y q
    have := sp y q x p
    dsimp at e
    omega
  rw [card_range] at le
  rw [Nat.card_Ico]
  omega

theorem spaced (sub : F ⊆ Ico a b ∩ S) (sp : ∀ x ∈ F, ∀ y ∈ F, x < y → x+3 ≤ y) :
    4*#F + 2*credit S (Ico a b) ≤ 6*num S (Ico a b)+10 := by
  obtain ⟨j,p,e⟩ := select S (Ico a b)
  have h := parity_size a b p
  have u := tracking sub j
  have v := fourth (sub.trans inter_subset_left) sp j
  have le : #F ≤ num S (Ico a b) := card_le_card sub
  have : #(part F j) ≤ #F := card_le_card (filter_subset _ _)
  unfold credit
  omega
end CycleLengths.Budget
