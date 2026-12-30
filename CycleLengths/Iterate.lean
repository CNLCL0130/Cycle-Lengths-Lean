import CycleLengths.Tests

namespace CycleLengths.Raise
open Finset Mesh
open scoped Pointwise
variable {ι : Type*} {V U : ι → Row} {X H S : Row} {I A : Finset ι}
  {D M L n i m : ℕ} {β a : ℚ} {b f : ι → ℚ}

structure Settings (M D L : ℕ) (β : ℚ) : Prop where
  mp : 0<M
  dp : 0<D
  lp : 6 ≤ L
  be : 0<β
  mult : Multiple M β

structure Source (D M w : ℕ) (β b f : ℚ) (V U : Row) : Prop where
  pair : PairSupply M w β b V U
  bp : 10*β ≤ b
  cp : 1/(D:ℚ) ≤ b-β
  mass : f-2*β ≤ b

lemma Source.step {V₀ U₀ Z Y : Row} {b₀ f₀ : ℚ}
    (cfg : Settings M D L β) (cell : H=Ico i (i+n)) (err : 1 ≤ β*(n/L:ℕ))
    (s : Source D M (n/L) β b₀ f₀ V₀ U₀)
    (reg : ∀ W ∈ trials D X V U I, Regular W H β L)
    (r₁ : Y ∈ layers X V U I) (r₂ : Y+V₀ ∈ layers X V U I) (r₃ : Z ∈ layers X V U I)
    (incl : Y ⊆ Z) (det : Y+V₀+U₀ ⊆ Z) (large : 2*β*D ≤ mean Y H) :
    mean Y H+f₀-15*β ≤ mean Z H ∨ (Budget.err Z H:ℚ) ≤ (D:ℚ)*(10*β*#H+1) := by
  obtain ⟨d,p,l,cap,t⟩ := s.pair.plus.window cfg.mp cfg.mult cfg.lp cfg.be err s.bp s.cp cfg.dp
  obtain ⟨e,q,_,_,u⟩ := s.pair.minus.window cfg.mp cfg.mult cfg.lp cfg.be err s.bp s.cp cfg.dp
  obtain ⟨de,shift⟩ := s.pair.forward.paired s.pair.backward p q
  subst e
  have le : 2*β*d ≤ mean Y H :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) (by linarith [cfg.be] : 0 ≤ 2*β)).trans large
  have ap : 7*β ≤ 1/(d:ℚ) := by linarith [s.bp,cfg.be]
  rcases two_steps p.pos cfg.be.le s.bp ap cap cell t u shift
    (trial_regular reg r₁ p.pos l) (trial_regular reg r₂ p.pos l)
    (trial_regular reg r₃ p.pos l) (Subset.refl _) det incl le with h|h
  · left;linarith [s.mass]
  right
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l)
    (add_nonneg (mul_nonneg (by linarith [cfg.be]) (Nat.cast_nonneg _)) zero_le_one))

lemma iterate (cfg : Settings M D L β) (cell : H=Ico i (i+n)) (err : 1 ≤ β*(n/L:ℕ))
    (sources : ∀ k ∈ I, Source D M (n/L) β (b k) (f k) (V k) (U k))
    (reg : ∀ W ∈ trials D X V U I, Regular W H β L) (large : 2*β*D ≤ mean X H)
    (sub : A ⊆ I) :
    mean X H+(∑ k ∈ A, f k)-15*β*#A ≤ mean (sums X V U A) H ∨
      (Budget.err (sums X V U A) H:ℚ) ≤ (D:ℚ)*(10*β*#H+1) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact Or.inl (by simp [sums])
  | @insert k A out ih =>
    obtain ⟨hk,hA⟩ := insert_subset_iff.mp sub
    obtain ⟨incl,det⟩ := sums_next X V U out
    rcases ih hA with h|h
    · obtain ⟨s₁,s₂⟩ := stages X V U hA
      rcases Source.step cfg cell err (sources _ hk) reg s₁ (s₂ _ hk) (stages X V U sub).1 incl det
        (large.trans (mean_mono H (sums_sub X V U A))) with e|e
      · left
        rw [card_insert_of_not_mem out,sum_insert out,Nat.cast_add,Nat.cast_one]
        linarith
      exact Or.inr e
    exact Or.inr ((Nat.cast_le.mpr (err_mono H incl)).trans h)

def loss (D m : ℕ) (β : ℚ) := (1+15*(m:ℚ)+33*D)*β

lemma loss_pos (D m : ℕ) (be : 0<β) : 0 < loss D m β :=
  mul_pos (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) be

lemma cell_credit (cfg : Settings M D L β) (cell : H=Ico i (i+n)) (err : 1 ≤ β*(n/L:ℕ))
    (sources : ∀ k ∈ I, Source D M (n/L) β (b k) (f k) (V k) (U k))
    (reg : ∀ W ∈ trials D X V U I, Regular W H β L)
    (large : 2*β*D ≤ a-β) (seed : a-β ≤ mean X H)
    (bound : a+∑ k ∈ I, f k ≤ 1) (sz : #I ≤ m) (incl : sums X V U I ⊆ S) :
    (a+(∑ k ∈ I, f k)-loss D m β)*#H ≤ (Budget.credit S H:ℚ) := by
  have lp : 0 ≤ (15:ℚ)*m*β := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) cfg.be.le
  have u : 0 ≤ (33:ℚ)*D*β := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) cfg.be.le
  have nh : (0:ℚ) ≤ #H := Nat.cast_nonneg _
  rcases iterate cfg cell err sources reg (large.trans seed) (Subset.refl I) with h|h
  · have t := h.trans (mean_mono H incl)
    have p := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sz) cfg.be.le
    have g : a+(∑ k ∈ I, f k)-loss D m β ≤ mean S H := by unfold loss;linarith
    apply (mul_le_mul_of_nonneg_right g nh).trans
    rw [card_mean]
    exact Nat.cast_le.mpr (le_max_left _ _)
  have hh : #H=n := by rw [cell,Nat.card_Ico];omega
  have v : 1 ≤ β*#H := err.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by rw [hh];exact Nat.div_le_self _ _)) cfg.be.le)
  have e := (Nat.cast_le.mpr (err_mono H incl)).trans h
  have e' := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg D : (0:ℚ) ≤ D)
  have c : #H ≤ Budget.credit S H + 3*Budget.err S H := by unfold Budget.credit;omega
  have c' : (#H:ℚ) ≤ Budget.credit S H + 3*(Budget.err S H:ℚ) := by exact_mod_cast c
  have k : a+(∑ k ∈ I, f k)-loss D m β ≤ 1-33*D*β := by unfold loss;linarith [cfg.be]
  apply (mul_le_mul_of_nonneg_right k nh).trans
  linarith
end CycleLengths.Raise
