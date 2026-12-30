import CycleLengths.Orbit

namespace CycleLengths.Raise
open Finset Mesh
open scoped Pointwise
variable {H X Y Z T U : Row} {d M i o t m L n j : ℕ} {β b : ℚ}

lemma lane_missing (r : ZMod d) (dp : 0 < d) (int : Interval H)
    (full : 1/(d:ℚ)-10*β ≤ mean (lane r X) H) :
    (#(lane r (H \ X)):ℚ) ≤ 10*β*#H+1 := by
  have t : lane r H \ (H ∩ lane r X) = lane r (H \ X) := by
    ext x
    simp only [lane,mem_filter,mem_sdiff,mem_inter]
    tauto
  have sub : H ∩ lane r X ⊆ lane r H := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).2⟩
  have u := card_sdiff_add_card_eq_card sub
  rw [t] at u
  have v := class_error r dp int
  rw [← u,Nat.cast_add,← card_mean] at v
  rw [div_eq_mul_inv] at v
  rw [one_div] at full
  linarith [mul_le_mul_of_nonneg_right full (Nat.cast_nonneg #H)]

lemma parity_full (dp : 0 < d) (be : 0 ≤ β) (int : Interval H) (hj : j<2)
    (full : ∀ x : ℕ, x%2=j → 1/(d:ℚ)-10*β ≤ mean (lane (x:ZMod d) X) H) :
    (Budget.err X H:ℚ) ≤ (d:ℚ)*(10*β*#H+1) := by
  letI : NeZero d := ⟨dp.ne'⟩
  let S := Budget.part (H \ X) j
  have step (r : ZMod d) (_ : r ∈ univ) : (#(lane r S):ℚ) ≤ 10*β*#H+1 := by
    by_cases e : (lane r S).Nonempty
    · obtain ⟨x,hx⟩ := e
      obtain ⟨g,hr⟩ := mem_filter.mp hx
      subst r
      apply le_trans _ (lane_missing _ dp int (full x (mem_filter.mp g).2))
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))
    rw [not_nonempty_iff_eq_empty.mp e, card_empty,Nat.cast_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) be) (Nat.cast_nonneg _)) zero_le_one
  have u := sum_le_card_nsmul univ (fun r : ZMod d => (#(lane r S):ℚ)) _ step
  rw [← Nat.cast_sum,lane_sum,card_univ,ZMod.card,nsmul_eq_mul] at u
  refine le_trans (Nat.cast_le.mpr ?_) u
  change Budget.err X H ≤ Budget.missing X H j
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact min_le_left _ _
  exact min_le_right _ _

def Admits (d M L n : ℕ) (β b : ℚ) (T : Row) :=
  ∃ o t m B, Window d M L n o t m β b B ∧ ∀ k ∈ B, o+d*k ∈ T

lemma boost (s : Admits d M L n β b T)
    (add : X+T ⊆ Y) (cell : H = Ico i (i+n))
    (rx : ∀ r : ZMod d, Regular (lane r X) H β L)
    (ry : ∀ r : ZMod d, Regular (lane r Y) H β L) :
    ∃ o ∈ T, ∀ r : ZMod d, 2*β ≤ mean (lane r X) H →
      min (1/(d:ℚ)) (mean (lane r X) H+b/2) - 5*β ≤ mean (lane (r+(o:ZMod d)) Y) H := by
  obtain ⟨o,t,m,B,w,u⟩ := s
  refine ⟨o,by simpa using u 0 w.zero,?_⟩
  intro r p
  apply one_step w _ cell (rx r) (ry _) p
  intro x hx k hk
  exact add (mem_add.mpr ⟨x,hx,_,u k hk,(add_assoc _ _ _).symm⟩)

lemma twice {a p q r : ℚ} (be : 0 ≤ β) (bp : 10*β ≤ b) (ap : 7*β ≤ a) (p0 : 2*β ≤ p)
    (u : min a (p+b/2)-5*β ≤ q) (v : 2*β ≤ q → min a (q+b/2)-5*β ≤ r) :
    min a (p+b)-10*β ≤ r := by
  have f : 7*β ≤ min a (p+b/2) := le_min ap (by linarith)
  have g := v (by linarith)
  have t : min a (p+b) - 5*β ≤ min a (q+b/2) := by
    refine le_min (by linarith [min_le_left a (p+b)]) ?_
    rcases le_total a (p+b/2) with h|h
    · rw [min_eq_left h] at u
      linarith [min_le_left a (p+b)]
    rw [min_eq_right h] at u
    linarith [min_le_right a (p+b)]
  linarith

theorem two_steps (dp : 0 < d) (be : 0 ≤ β) (bp : 10*β ≤ b) (ap : 7*β ≤ 1/(d:ℚ))
    (bound : b ≤ 1/(d:ℚ)+β) (cell : H = Ico i (i+n))
    (t1 : Admits d M L n β b T) (t2 : Admits d M L n β b U)
    (shift : ∀ v ∈ T, ∀ u ∈ U, (v:ZMod d)+u = -2)
    (rx : ∀ r : ZMod d, Regular (lane r X) H β L)
    (ry : ∀ r : ZMod d, Regular (lane r Y) H β L)
    (rz : ∀ r : ZMod d, Regular (lane r Z) H β L)
    (ad : X+T ⊆ Y) (ad' : Y+U ⊆ Z) (sub : X ⊆ Z) (large : 2*β*d ≤ mean X H) :
    mean X H+b-13*β ≤ mean Z H ∨ (Budget.err Z H:ℚ) ≤ (d:ℚ)*(10*β*#H+1) := by
  letI : NeZero d := ⟨dp.ne'⟩
  obtain ⟨x,hx,e⟩ := boost t1 ad cell rx ry
  obtain ⟨y,hy,f⟩ := boost t2 ad' cell ry rz
  let p := fun r : ZMod d => mean (lane r X) H
  let q := fun r : ZMod d => mean (lane r Z) H
  have h (r : ZMod d) (hr : 2*β ≤ p r) : min (1/(d:ℚ)) (p r+b) - 10*β ≤ q (r-2) := by
    have g := twice be bp ap hr (e r hr) (f (r+x))
    rw [add_assoc,shift x hx y hy,← sub_eq_add_neg] at g
    exact g
  rw [← sum_lanes d X H] at large
  rcases dense_or_gain p q be large bound h with ⟨r,t⟩|⟨a,ha,k⟩
  · left
    have v := t.trans (gain r H sub)
    linarith
  exact Or.inr (parity_full dp be ⟨_,_,cell⟩ ha k)
end CycleLengths.Raise
