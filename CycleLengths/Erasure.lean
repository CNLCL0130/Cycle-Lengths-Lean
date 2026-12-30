import CycleLengths.Lost
namespace CycleLengths.Segment
open Finset SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} {a d : ℕ} {P : Segment G a}

structure Erasure (P : Segment G a) (d : ℕ) where
  A : Finset Edge
  ok : ∀ i ∈ A, P.chord (left i) (right i)
  pk : Pack left right A
  mult : ∀ i ∈ A, d ∣ gain i
  bound : #P.vertices ≤ 4*(∑ i ∈ A, gain i/d)

lemma erasure (P : Segment G a) (big : 2 < d) (dv : d ∣ P.modulus) :
    Nonempty (P.Erasure d) := by
  by_cases pos : 0 < #P.vertices
  case neg =>
    exact ⟨⟨∅,by simp,by simp [Pack],by simp,by omega⟩⟩
  have gp := (P.lemma3_4 pos).1
  have le := Nat.le_of_dvd gp dv
  obtain ⟨B,s,n,h⟩ := half_nested (P:=P) (A:=P.chords) (by omega) (fun i hi => valid i hi)
  obtain ⟨A,t,p,k,_⟩ := nested_pack (P:=P) (fun i hi => valid i (s hi)) n
  have ok (i) (hi : i ∈ A) := valid i (s (t hi))
  have mult (i) (hi : i ∈ A) : d ∣ gain i := dv.trans (dvd (single (ok i hi)))
  refine ⟨⟨A,ok,p,mult,?_⟩⟩
  have q : d*(∑ i ∈ A, gain i/d) = ∑ i ∈ A, gain i := by
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun i hi => Nat.mul_div_cancel' (mult i hi))
  have hb : #B ≤ ∑ i ∈ A, gain i/d := Nat.le_of_mul_le_mul_left
    (((Nat.mul_le_mul_right _ le).trans k).trans q.ge) (by omega)
  have size : #P.vertices ≤ 2*#P.chords := ends_bound
  omega

namespace Erasure
variable (E : P.Erasure d)

def loss := ∑ i ∈ E.A, gain i/d
def removed := E.A.biUnion (inside left right)
def rank (x : ℕ) := #(range x \ E.removed)

lemma amount {B : Finset Edge} (s : B ⊆ E.A) :
    #(B.biUnion (inside left right)) = d * (∑ i ∈ B, gain i/d) := by
  have dis : (B : Set Edge).PairwiseDisjoint (inside left right) := by
    intro i hi j hj ne
    have u := E.pk i (s hi) j (s hj) ne
    apply disjoint_left.mpr
    intro x hx hy
    have := mem_Ioo.mp hx
    have := mem_Ioo.mp hy
    omega
  rw [card_biUnion dis,Finset.mul_sum]
  exact sum_congr rfl fun i hi => by
    rw [Nat.mul_div_cancel' (E.mult _ (s hi))]
    exact Nat.card_Ioo _ _

lemma size : #E.removed = d*E.loss := E.amount (Subset.refl _)
lemma sub : E.removed ⊆ range a := by
  intro x hx
  obtain ⟨i,hi,t⟩ := mem_biUnion.mp hx
  exact mem_range.mpr ((mem_Ioo.mp t).2.trans_le (E.ok i hi).2.1)

lemma last : E.rank a + d*E.loss = a := by
  unfold rank
  rw [← E.size,card_sdiff_add_card_eq_card E.sub,card_range]

lemma limit {x : ℕ} (h : x ≤ a) : E.rank x + d*E.loss ≤ a := by
  have e : E.rank x ≤ E.rank a :=
    card_le_card (sdiff_subset_sdiff (range_mono h) (Subset.refl _))
  exact (Nat.add_le_add_right e _).trans E.last.le

lemma strict {x y : ℕ} (h : x < y) (out : x ∉ E.removed) : E.rank x < E.rank y := by
  apply card_lt_card
  apply (ssubset_iff_of_subset (sdiff_subset_sdiff (range_mono h.le) (Subset.refl _))).mpr
  exact ⟨x,mem_sdiff.mpr ⟨mem_range.mpr h,out⟩,by simp⟩

lemma modular {x : ℕ} (out : x ∉ E.removed) : (E.rank x : ZMod d) = x := by
  let B := E.A.filter fun i => right i ≤ x
  have t : range x ∩ E.removed = B.biUnion (inside left right) := by
    ext y
    constructor
    · intro h
      obtain ⟨le,hy⟩ := mem_inter.mp h
      obtain ⟨i,hi,g⟩ := mem_biUnion.mp hy
      have low := (mem_Ioo.mp g).1.trans (mem_range.mp le)
      have u : right i ≤ x := le_of_not_gt (fun p =>
        out (mem_biUnion.mpr ⟨i,hi,mem_Ioo.mpr ⟨low,p⟩⟩))
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,u⟩,g⟩
    intro h
    obtain ⟨i,hi,g⟩ := mem_biUnion.mp h
    obtain ⟨m,e⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨mem_range.mpr ((mem_Ioo.mp g).2.trans_le e),mem_biUnion.mpr ⟨i,m,g⟩⟩
  have eq : E.rank x + #(range x ∩ E.removed) = x := by
    unfold rank
    rw [card_sdiff_add_card_inter,card_range]
  rw [t,E.amount (filter_subset _ _)] at eq
  have e := congrArg (fun n : ℕ => (n : ZMod d)) eq
  simpa using e
end Erasure
end CycleLengths.Segment
