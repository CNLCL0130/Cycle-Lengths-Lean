import CycleLengths.QuotaScale
namespace CycleLengths.Shorten.Cal
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {P R : Row} {big : ℕ → Row} {dest₀ : ℕ → ℕ} {dense : ℕ → Prop}

variable {K E : ℚ}
open scoped Classical
variable {G : Row} {C N Q : ℕ}
variable {O : Row} {Z₀ Q₁ : ℕ}
variable {B₀ q₀ h₀ w₀ b₀ Q₀ : ℕ}
variable {A₀ D₀ J₀ : ℕ}


def offset (L w₀ : ℕ) : ℚ := 2*(L:ℚ)*w₀
def refinementFee (n t C L r w₀ : ℕ) :=
  6*L*(1/(C:ℚ))*unitWidth n t+2*L*(2*(r:ℚ))+2*offset L w₀

lemma tests (cp : 0<C) (lp : 0<L) (p : 0<t) (np : 0<N)
    (large : gauge N C L t ≤ n) (small : w₀ ≤ unitWidth n (gauge N C L t))
    (r₀ : r ≤ w₀) (error : u ≤ w₀) :
    ∃ w b d, TestsOK n N t C (2*resolution C L) (scale C L t) (gauge N C L t)
      L r w b d (unitWidth n (gauge N C L t)) u (offset L w₀) := by
  let Q := scale C L t
  let U := gauge N C L t
  let d := unitWidth n Q
  let h := unitWidth n U
  have q : 0<Q := scale_pos cp L p
  have step : Q ≤ U := gauge_size _ _ _ _
  have e := q.trans_le step
  have k : 2*t ≤ n := (scale_two cp _ t).trans (step.trans large)
  have bound : h ≤ d := unit_decreases q step n
  have a : w₀ ≤ d := small.trans bound
  refine ⟨2*d,12*L*d,d,p,k,np,q,?_,unit_pos _ _,unit_large e,
    side q (unit_large q) (unit_small e large) (unit_pos _ _) (r₀.trans small),
    factor p (by omega) (unit_large q),?_⟩
  · change d+h ≤ 2*d
    omega
  exact fun _ l => quota cp lp p (step.trans large) (r₀.trans a) (unit_pos _ _)
    (unit_small q (step.trans large)) (error.trans (Nat.cast_le.mpr a))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) (by positivity)) l

lemma fees (cp : 0<C) (p : 0<t) (large : t ≤ n)
    (price : 12*B₀*L ≤ C) (leak : 6*B₀*t*w₀ ≤ n)
    (expense : 4*B₀*L*t*w₀ ≤ n) (r₀ : r ≤ w₀) (wp : 0<w₀) :
    Allowance n B₀ t w₀ (offset L w₀) (refinementFee n t C L r w₀) := by
  have s : (B₀:ℚ)*t*(6*L*(1/(C:ℚ))*unitWidth n t) ≤ n := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr cp : (0:ℚ)<C)
    have z := (Nat.mul_le_mul_left (12*B₀*L) (unit_small p large)).trans
      (Nat.mul_le_mul_right _ price)
    have q : (12:ℚ)*B₀*L*(t*unitWidth n t) ≤ C*(2*(n:ℚ)) := by exact_mod_cast z
    have a : (1/(C:ℚ))*C=1 := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr cp.ne')
    rw [show (B₀:ℚ)*t*(6*L*(1/(C:ℚ))*unitWidth n t)*C =
      B₀*t*(6*L*unitWidth n t)*((1/(C:ℚ))*C) by ring,a]
    linarith
  have t₀ : (4:ℚ)*B₀*L*t*w₀ ≤ n := by exact_mod_cast expense
  have y : (4:ℚ)*B₀*L*t*r ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left _ r₀).trans expense
  have o : (0:ℚ) ≤ offset L w₀ := by unfold offset;positivity
  refine ⟨?_,o,?_,?_,?_⟩
  · linarith [Nat.mul_le_mul_left (B₀*t) (show 4*w₀+2 ≤ 6*w₀ by omega)]
  · unfold offset
    linarith [Nat.cast_nonneg (α:=ℚ) n]
  · unfold refinementFee
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) (div_nonneg zero_le_one (Nat.cast_nonneg _))) (Nat.cast_nonneg _)) (by positivity)) (by positivity)
  unfold refinementFee offset
  linarith [Nat.cast_nonneg (α:=ℚ) n]

lemma fineCost (cp : 0<C) (p : 0<t) (_lp : 0<L) (large : t ≤ n)
    (lower : 8*B₀*N ≤ C) (price : 12*B₀*L ≤ C) (leak : 6*B₀*t*w₀ ≤ n)
    (expense : 4*B₀*L*t*w₀ ≤ n) (r₀ : r ≤ w₀) (wp : 0<w₀)
    (safe : 4*C*t*r ≤ h) (refine : N ∣ t) :
    FineCosts n N t C r h B₀ w₀ L (offset L w₀) (refinementFee n t C L r w₀) := by
  have g : (0:ℚ) ≤ offset L w₀ := by unfold offset;positivity
  refine ⟨lower,?_,safe,fees cp p large price leak expense r₀ wp,?_,?_,refine⟩
  · linarith [Nat.mul_le_mul_left (B₀*t) r₀]
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (add_nonneg (mul_nonneg (mul_nonneg (by positivity) (div_nonneg zero_le_one (Nat.cast_nonneg _))) (Nat.cast_nonneg _)) (by positivity))
end CycleLengths.Shorten.Cal
