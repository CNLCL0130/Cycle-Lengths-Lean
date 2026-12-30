import CycleLengths.Classes

namespace CycleLengths.Mesh
open Finset
variable {N q y i : ℕ} {P : Finset Row} {H J : Row}

structure Tiling (P : Finset Row) (H : Row) : Prop where
  union : P.biUnion id = H
  dis : (P : Set Row).PairwiseDisjoint id
  int : ∀ J ∈ P, Interval J

lemma Tiling.sub (t : Tiling P H) (h : J ∈ P) : J ⊆ H := by
  rw [← t.union]
  exact fun i hi => mem_biUnion.mpr ⟨J,h,hi⟩

lemma Tiling.total (t : Tiling P H) : ∑ J ∈ P, #J = #H := by
  rw [← t.union,card_biUnion t.dis]
  rfl

lemma Tiling.sum (t : Tiling P H) {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ J ∈ P, ∑ x ∈ J, f x = ∑ x ∈ H, f x := by
  rw [← t.union,sum_biUnion t.dis]
  rfl

lemma label_lt (hn : 0<N) (hp : 0<q) (hi : i<N) (hy : y ≤ q) :
    label N q i < y ↔ (q-y)*N/q ≤ i := by
  rw [label,Nat.div_lt_iff_lt_mul hn,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hp]
  have s : (N-1-i)*q+(i+1)*q=q*N := by
    rw [← Nat.add_mul,show N-1-i+(i+1)=N by omega,Nat.mul_comm]
  have t : (q-y)*N+y*N=q*N := by rw [← Nat.add_mul,Nat.sub_add_cancel hy]
  rw [Nat.succ_eq_add_one]
  omega

lemma block_eq (hn : 0<N) (hp : 0<q) (hy : y<q) :
    block N (label N q) y = Ico ((q-(y+1))*N/q) ((q-y)*N/q) := by
  ext i
  rw [block,mem_filter,mem_range,mem_Ico]
  have u : (q-y)*N/q ≤ N := by
    rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hp,Nat.succ_mul,Nat.mul_comm N]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (by omega)
  by_cases h : i<N
  · have := label_lt hn hp h hy.le
    have := label_lt hn hp h (show y+1 ≤ q from hy)
    omega
  omega

lemma block_size (hp : 0<q) (hy : y<q) (large : 2*q ≤ N) :
    N ≤ 2*q*#(block N (label N q) y) ∧ q*#(block N (label N q) y) ≤ 2*N := by
  rw [block_eq (by omega) hp hy,Nat.card_Ico,Nat.mul_assoc]
  let a := (q-(y+1))*N
  let b := (q-y)*N
  have eq : a+N=b := by
    unfold a b
    rw [← Nat.succ_mul,show (q-(y+1)).succ=q-y by omega]
  have l := Nat.mul_div_le a q
  have l' := Nat.lt_mul_div_succ a hp
  have r := Nat.mul_div_le b q
  have r' := Nat.lt_mul_div_succ b hp
  rw [Nat.mul_succ] at l' r'
  change N ≤ 2*(q*(b/q-a/q)) ∧ q*(b/q-a/q) ≤ 2*N
  rw [Nat.mul_sub]
  omega

def grid (N q : ℕ) := (range q).image (block N (label N q))

lemma grid_tiling (hn : 0<N) (hp : 0<q) : Tiling (grid N q) (range N) := by
  constructor
  · ext i
    constructor
    · intro hi
      obtain ⟨J,hj,h⟩ := mem_biUnion.mp hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hj
      exact (mem_filter.mp h).1
    intro hi
    have l := (label_lt hn hp (mem_range.mp hi) (le_refl q)).mpr (by simp)
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr l),mem_filter.mpr ⟨hi,rfl⟩⟩
  · intro x hx y hy ne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    apply disjoint_left.mpr
    intro z u v
    exact ne (congrArg _ ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2))
  intro J hj
  obtain ⟨y,l,rfl⟩ := mem_image.mp hj
  exact ⟨_,_,block_eq hn hp (mem_range.mp l)⟩

end CycleLengths.Mesh
