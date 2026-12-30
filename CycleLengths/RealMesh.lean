import CycleLengths.Subdivision
import Mathlib.Data.Real.Archimedean

namespace CycleLengths.Mesh
open Finset

lemma reciprocal {δ : ℝ} (h : 0 < δ) : ∃ a : ℕ, 0 < a ∧ 1 / (a:ℝ) < δ := by
  obtain ⟨a,ha⟩ := exists_nat_one_div_lt h
  exact ⟨a+1, Nat.succ_pos _, by simpa using ha⟩

theorem subdivision {η ξ t₀ : ℝ} (hη : 0 < η) (hξ : 0 < ξ) (ht : 0 < t₀)
    (m : ℕ) (u : ℝ → ℝ) (hu : ∀ t, 0 < t → 0 < u t) :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, 0 < q ∧ (∃ j : ℕ, q = 2^j) ∧ 1 / (q:ℝ) < t₀) ∧
      ∀ N : ℕ, 0 < N → ∀ S : Finset Row, #S ≤ m →
      ∃ q ∈ Q, ∃ E : Row, E ⊆ range N ∧ (#E:ℝ) ≤ ξ*N ∧
        ∀ X ∈ S, ∀ J : Row, J ⊆ range N → Interval J → u (1 / (q:ℝ))*N ≤ #J →
          ∀ y, J ⊆ block N (label N q) y →
            η < |(mean X J:ℝ) - (mean X (block N (label N q) y):ℝ)| → J ⊆ E := by
  obtain ⟨e,ep,ee⟩ := reciprocal hη
  obtain ⟨d,dp,dd⟩ := reciprocal hξ
  obtain ⟨B,bp,bb⟩ := reciprocal ht
  have ex (q : ℕ) : ∃ z : ℕ, 0 < z ∧ (0 < q → 1 / (z:ℝ) < u (1 / (q:ℝ))) := by
    by_cases h : 0 < q
    · obtain ⟨z,p,t⟩ := reciprocal (hu _ (one_div_pos.mpr (Nat.cast_pos.mpr h)))
      exact ⟨z,p,fun _ => t⟩
    · exact ⟨1,by decide,fun h' => False.elim (h h')⟩
  choose U up uu using ex
  obtain ⟨Q,p,r⟩ := lemma3_7 e d B m U up
  refine ⟨Q,?_,?_⟩
  · intro q hq
    obtain ⟨a,c⟩ := p q hq
    exact ⟨bp.trans a,c,(one_div_le_one_div_of_le (Nat.cast_pos.mpr bp)
      (Nat.cast_le.mpr a.le)).trans_lt bb⟩
  intro N hn S hs
  obtain ⟨q,hq,h⟩ := r N hn S hs
  refine ⟨q,hq,exceptions N q e (U q) S,?_,?_,?_⟩
  · intro i hi
    obtain ⟨X,_,J,hj,hij⟩ := exceptional_iff.mp hi
    exact hj.1 hij
  · apply le_trans _ (mul_le_mul_of_nonneg_right dd.le (Nat.cast_nonneg N))
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀' (Nat.cast_pos.mpr dp)]
    exact_mod_cast h
  intro X hx J j i l y a t x xj
  refine exceptional_iff.mpr ⟨X,hx,J,⟨j,i,?_,y,a,?_⟩,xj⟩
  · have v := (mul_le_mul_of_nonneg_right (uu q (bp.trans (p q hq).1)).le
      (Nat.cast_nonneg N)).trans l
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀' (Nat.cast_pos.mpr (up q))] at v
    exact_mod_cast v
  · have v := (div_lt_iff₀' (Nat.cast_pos.mpr ep)).mp (ee.trans t)
    have w : (1:ℝ) < ((↑e * |mean X J - mean X (block N (label N q) y)| : ℚ):ℝ) := by
      simpa only [Rat.cast_mul,Rat.cast_abs,Rat.cast_sub,Rat.cast_natCast] using v
    exact_mod_cast w
end CycleLengths.Mesh
