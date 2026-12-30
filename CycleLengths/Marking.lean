import CycleLengths.Stars

/-! Finite uniform replacement of the subsequence selection in Lemma 4.1.
The threshold imposed on unmarked stars may depend on the cap on marked stars. -/
open Finset
namespace CycleLengths

def cap (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | r+1, k => max k (cap f r (k+f k))

lemma heavy_card {n t : ℕ} (hn : 0<n) (ht : 0<t) (P : Finset ℕ) (w : ℕ → ℕ)
    (mass : ∑ i ∈ P, w i ≤ n) (big : ∀ i ∈ P, n/t < w i) : #P ≤ t := by
  by_cases h : P.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  have c := sum_lt_sum_of_nonempty h (f := fun _ => n) (g := fun i => w i * t)
    (fun i hi => (Nat.div_lt_iff_lt_mul ht).mp (big i hi))
  rw [sum_const,smul_eq_mul,← sum_mul] at c
  have e := c.trans_le (Nat.mul_le_mul_right t mass)
  rw [Nat.mul_comm n t] at e
  exact ((Nat.mul_lt_mul_right hn).mp e).le

theorem mark_aux (f : ℕ → ℕ) (fp : ∀ k, 0 < f k)
    (n d : ℕ) (hn : 0 < n) (S : Finset ℕ) (w : ℕ → ℕ)
    (mass : ∑ i ∈ S, w i = n) (fuel k : ℕ) (B : Finset ℕ) (sub : B ⊆ S) (count : #B ≤ k)
    (room : n < (∑ i ∈ B, w i) + fuel * (n/d+1)) :
    ∃ m ≤ cap f fuel k, ∃ M ⊆ S, ∃ O ⊆ S \ M,
      B ⊆ M ∧ #M ≤ m ∧ (∑ i ∈ O, w i) ≤ n/d ∧
      ∀ i ∈ S, i ∉ M → i ∉ O → w i ≤ n / f m := by
  induction fuel generalizing B k with
  | zero =>
    have e := sum_le_sum_of_subset (f := w) sub
    simp only [Nat.zero_mul] at room
    omega
  | succ r ih =>
    let D := (S \ B).filter fun i => n / f k < w i
    have s : D ⊆ S \ B := filter_subset _ _
    have t : D ⊆ S := Subset.trans s sdiff_subset
    by_cases small : (∑ i ∈ D, w i) ≤ n/d
    · refine ⟨k,by rw [cap]; exact le_max_left _ _,B,sub,D,s,Subset.refl _,count,small,?_⟩
      intro i hi no nd
      by_contra! h
      exact nd (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,no⟩,h⟩)
    have dis : Disjoint B D := disjoint_left.mpr fun i hi hj => (mem_sdiff.mp (s hj)).2 hi
    have size := heavy_card hn (fp k) D w ((sum_le_sum_of_subset t).trans mass.le)
      (fun _ hi => (mem_filter.mp hi).2)
    have le := card_union_le B D
    have now : n < (∑ i ∈ B ∪ D, w i) + r*(n/d+1) := by
      rw [sum_union dis]
      rw [Nat.succ_mul] at room
      omega
    obtain ⟨m,hm,M,ms,O,os,bm,h⟩ := ih (k+f k) (B ∪ D) (union_subset sub t) (by omega) now
    exact ⟨m,by rw [cap]; exact hm.trans (le_max_right _ _),M,ms,O,os,
      Subset.trans subset_union_left bm,h⟩

theorem mark_split (f : ℕ → ℕ) (fp : ∀ k, 0 < f k)
    (n d : ℕ) (hn : 0<n) (hd : 0<d) (S : Finset ℕ) (w : ℕ → ℕ)
    (mass : ∑ i ∈ S, w i = n) (z : ℕ) (hz : z ∈ S) :
    ∃ m ≤ cap f d 1, ∃ M ⊆ S, ∃ O ⊆ S \ M,
      z ∈ M ∧ #M ≤ m ∧ (∑ i ∈ O, w i) ≤ n/d ∧
      ∀ i ∈ S, i ∉ M → i ∉ O → w i ≤ n / f m := by
  have p := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n/d))
  rw [Nat.mul_comm] at p
  change n < d*(n/d+1) at p
  obtain ⟨m,le,M,s,O,t,sub,h⟩ := mark_aux f fp n d hn S w mass d 1 {z}
    (singleton_subset_iff.mpr hz) (by simp) (by omega)
  exact ⟨m,le,M,s,O,t,sub (mem_singleton_self _),h⟩
end CycleLengths
