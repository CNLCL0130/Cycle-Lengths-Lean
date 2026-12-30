import CycleLengths.ExactBound
import CycleLengths.SharpFamily
import CycleLengths.Linear
import CycleLengths.RealMesh
namespace CycleLengths
open Finset SimpleGraph
universe u

/-- Attained spectrum cardinalities on n labelled vertices. -/
def counts (n : ℕ) : Set ℕ :=
  {m | ∃ G : SimpleGraph (Fin n), G.IsHamiltonian ∧
        (∀ [DecidableRel G.Adj], 3 ≤ G.minDegree) ∧ #(spectrum G)=m}

/-- Combine the universal bound and the construction, with a common threshold. -/
theorem exact_minimum :
    ∃ N : ℕ, ∀ n ≥ N, IsLeast (counts n) ((n+5)/6+3) := by
  classical
  obtain ⟨N,v⟩ := theorem2.{0}
  refine ⟨max N 31,?_⟩
  intro n hn
  obtain ⟨G,ham,deg,_,size⟩ := Example.sharp_family n (by unfold ceil6;omega)
  refine ⟨⟨G,ham,deg,size⟩,?_⟩
  rintro m ⟨H,h,d,rfl⟩
  have a := v (Fin n) H (by rw [Fintype.card_fin];omega) h d
  rw [Fintype.card_fin] at a
  exact a

lemma as_real_bound {n D p : ℕ} (hd : 0<D) (h : n ≤ D*p) :
    (1/(D:ℝ))*n ≤ (p:ℝ) := by
  have e : (0:ℝ)<D := Nat.cast_pos.mpr hd
  rw [one_div,inv_mul_le_iff₀ e]
  exact_mod_cast h

/-- A single positive real constant works for both versions of Theorem 1. -/
theorem linear_real :
    ∃ c : ℝ, 0<c ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.IsHamiltonian → 3 ≤ G.minDegree →
      c * Fintype.card V ≤ (#(spectrum G):ℝ) ∧
      ∀ x y, G.Adj x y → c * Fintype.card V ≤ (#(through G x y):ℝ) := by
  obtain ⟨D,h,v⟩ := theorem1.{u}
  obtain ⟨E,_,w⟩ := prescribed.{u}
  have p : 0<max D E := by omega
  refine ⟨1/((max D E : ℕ):ℝ),one_div_pos.mpr (Nat.cast_pos.mpr p),?_⟩
  intro V _ _ G _ ham deg
  refine ⟨as_real_bound p ((v V G ham deg).trans (Nat.mul_le_mul_right _ (le_max_left _ _))),?_⟩
  intro x y edge
  exact as_real_bound p ((w V G ham deg x y edge).trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
end CycleLengths
