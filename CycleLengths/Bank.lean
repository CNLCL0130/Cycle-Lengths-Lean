import CycleLengths.Restrict
namespace CycleLengths.Budget
open Finset Mesh
variable {P Q : Finset Row} {H J S : Row}

/-- A family of disjoint nonempty intervals inside H. -/
structure Family (P : Finset Row) (H : Row) : Prop where
  sub : ∀ A ∈ P, A ⊆ H
  dis : (P : Set Row).PairwiseDisjoint id
  int : ∀ A ∈ P, Interval A
  ne : ∀ A ∈ P, A.Nonempty

lemma of_tiling (t : Tiling P H) (sub : H ⊆ J) : Family (P.erase ∅) J := by
  refine ⟨fun A h => (t.sub (mem_erase.mp h).2).trans sub,?_,
    fun A h => t.int A (mem_erase.mp h).2,fun A h => nonempty_iff_ne_empty.mpr (mem_erase.mp h).1⟩
  exact fun A h B g => t.dis (mem_erase.mp h).2 (mem_erase.mp g).2

lemma total_erase (S : Row) (P : Finset Row) : total S (P.erase ∅) = total S P := by
  by_cases h : ∅ ∈ P
  · have a := sum_erase_add P (credit S) h
    rwa [credit_empty,add_zero] at a
  rw [erase_eq_of_not_mem h]

lemma Family.mono (f : Family P H) (sub : H ⊆ J) : Family P J :=
  ⟨fun A h => (f.sub A h).trans sub,f.dis,f.int,f.ne⟩

lemma Family.empty (H : Row) : Family ∅ H := by
  constructor <;> simp

lemma Family.sep (p : Family P H) (q : Family Q J) (d : Disjoint H J) : Disjoint P Q := by
  apply disjoint_left.mpr
  intro A h g
  obtain ⟨x,hx⟩ := p.ne A h
  exact disjoint_left.mp d (p.sub A h hx) (q.sub A g hx)

lemma Family.merge {ι : Type*} {I : Finset ι} {F : ι → Finset Row} {R : ι → Row}
    (f : ∀ i ∈ I, Family (F i) (R i)) (d : (I:Set ι).PairwiseDisjoint R)
    (sub : ∀ i ∈ I, R i ⊆ H) :
    Family (I.biUnion F) H ∧ (I:Set ι).PairwiseDisjoint F := by
  refine ⟨⟨?_,?_,?_,?_⟩,fun i hi j hj v => (f _ hi).sep (f _ hj) (d hi hj v)⟩
  · intro A h
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp h
    exact ((f i hi).sub A e).trans (sub i hi)
  · intro A h B g ne
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp h
    obtain ⟨j,hj,u⟩ := mem_biUnion.mp g
    by_cases eq : i=j
    · subst j
      exact (f i hi).dis e u ne
    exact (d hi hj eq).mono ((f i hi).sub A e) ((f j hj).sub B u)
  · intro A h
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp h
    exact (f i hi).int A e
  intro A h
  obtain ⟨i,hi,e⟩ := mem_biUnion.mp h
  exact (f i hi).ne A e

lemma restrict_family (S : Row) (t : Tiling P H) (J : Row) (int : Interval J) :
    ∃ F, Family F J ∧ #F ≤ #P ∧ total S P ≤ total S F + #(H \ J) := by
  obtain ⟨F,f,c,h⟩ := restrict S t J int
  refine ⟨F.erase ∅,of_tiling f inter_subset_right,(card_le_card (erase_subset _ _)).trans c,?_⟩
  rwa [total_erase]
end CycleLengths.Budget
