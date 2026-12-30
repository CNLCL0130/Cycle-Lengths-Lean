import CycleLengths.AlternatingRank
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι κ : Type*} {S : Finset ι} {X Y : ι → ℕ} {s : ℕ → ℕ} {d k : ℕ} {i j : ι}

lemma low_growth (g : ℕ → ℕ) (b : ℕ) (steps : 0<k) (cap : d*g k ≤ k*b) :
    ∃ i < k, d*g (i+1) ≤ d*g i+b := by
  by_contra! h
  have go (a) (ha : a ≤ k) : a*b+a ≤ d*g a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul]
      have := ih (by omega)
      have := h _ ha
      omega
  have := go k le_rfl
  omega

lemma small_change [DecidableEq ι] (g : ℕ → ι → ℕ) (S : Finset ι)
    (inc : ∀ a < k, ∀ i ∈ S, g a i ≤ g (a+1) i)
    (steps : 0<k) (cap : ∀ i ∈ S, d*g k i ≤ k) :
    ∃ a < k, ∃ A ⊆ S, d*#(S \ A) ≤ #S ∧ ∀ i ∈ A, g (a+1) i=g a i := by
  classical
  have v := sum_le_sum cap
  rw [← mul_sum,sum_const,smul_eq_mul,mul_comm #S] at v
  obtain ⟨a,ha,h⟩ := low_growth (fun a => ∑ i ∈ S, g a i) #S steps v
  let A := S.filter fun i => g (a+1) i = g a i
  refine ⟨a,ha,A,filter_subset _ _,?_,fun i hi => (mem_filter.mp hi).2⟩
  have z : ∑ i ∈ S, (g a i + if i ∈ S \ A then 1 else 0) ≤ ∑ i ∈ S, g (a+1) i := by
    apply sum_le_sum
    intro i hi
    have := inc _ ha _ hi
    split
    · rename_i u
      have : g (a+1) i ≠ g a i := fun eq => (mem_sdiff.mp u).2 (mem_filter.mpr ⟨hi,eq⟩)
      omega
    omega
  rw [sum_add_distrib,← sum_filter,show S.filter (· ∈ S \ A) = S \ A by
    ext i;simp only [mem_filter,mem_sdiff];tauto,sum_const,smul_eq_mul,mul_one] at z
  have m := Nat.mul_le_mul_left d z
  rw [Nat.mul_add] at m
  omega

def cluster [DecidableEq κ] (S : Finset ι) (C : ι → κ) (i : ι) :=
  S.filter fun j => C j=C i

theorem rank_selection [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (C : ι → κ) (X Y : ι → ℕ)
    (steps : 0<k) (len : 8*d ≤ k) (shrink : ∀ a < k, s (a+1) ≤ s a)
    (cap : ∀ i ∈ S, ¬trail (cluster S C i) X Y (s k) 9 i) :
    ∃ a < k, ∃ A ⊆ S, d*#(S \ A) ≤ #S ∧ ∃ r : ι → ℕ,
    ∀ i ∈ A, ∀ j ∈ A, C i=C j → close (s a) (s (a+1)) (X i) (X j) →
    close (s a) (s (a+1)) (Y i) (Y j) →
    r i=r j ∧ (X i+s (a+1) ≤ X j → ¬zig (s (a+1)) (r i) (Y i) (Y j)) := by
  let g := fun a i => zRank (cluster S C i) X Y (s a) i
  have mem (i) (hi : i ∈ S) : i ∈ cluster S C i := mem_filter.mpr ⟨hi,rfl⟩
  have inc (a) (ha : a<k) (i) (hi : i ∈ S) : g a i ≤ g (a+1) i :=
    zRank_mono (mem _ hi) _ _ (shrink _ ha)
  have bound (i) (hi : i ∈ S) : d*g k i ≤ k := by
    have h : g k i ≠ 9 := by
      intro e
      have t : trail (cluster S C i) X Y (s k) (g k i) i := rank_trail (mem _ hi) _ _ _
      rw [e] at t
      exact cap i hi t
    have w : g k i ≤ 9 := zRank_le _ _ _ _ _
    rw [mul_comm]
    exact (Nat.mul_le_mul_right d (show g k i ≤ 8 by omega)).trans len
  obtain ⟨a,ha,A,sub,cost,f⟩ := small_change g S inc steps bound
  refine ⟨a,ha,A,sub,cost,g a,?_⟩
  intro i hi j hj eq x y
  have w : cluster S C i=cluster S C j := by simp only [cluster,eq]
  have p := f j hj
  dsimp only [g] at p ⊢
  rw [← w] at p ⊢
  have v : j ∈ cluster S C i := w.symm ▸ mem j (sub hj)
  apply stable_order (mem i (sub hi)) v (shrink a ha) (f i hi) p _ x y
  intro t
  have l : s k ≤ s a := by
    suffices ∀ b, a ≤ b → b ≤ k → s b ≤ s a from this k ha.le le_rfl
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => intro;exact le_rfl
    | succ b _ ih =>
      intro hb
      exact (shrink _ hb).trans (ih (by omega))
  exact cap i (sub hi) (t.shift (mem _ (sub hi)) l
    ⟨Nat.add_le_add_left l _,Nat.add_le_add_left l _⟩
    ⟨Nat.add_le_add_left l _,Nat.add_le_add_left l _⟩)
end CycleLengths.Shorten
