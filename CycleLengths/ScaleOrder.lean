import CycleLengths.ScaleTests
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


def slots (q₀ t : ℕ) := q₀+(q₀*(t^2+1))^2
def step (L : ℕ) := 32*coefficient L
def sortRate (L t k : ℕ) := t^2*(12*step L)+3*k*(2*(step L+1)+1)
def threshold (N C L t B₀ q₀ : ℕ) :=
  gauge N C L t + 12*B₀*t + 8*B₀*L*t + (2*room (slots q₀ t) q₀+1) +
    2*q₀*sortRate L t (slots q₀ t)

lemma rate (wp : 0<w₀) (r₀ : r ≤ w₀) (L t k) :
    sortingCost t k (step L*w₀) r ≤ sortRate L t k*w₀ := by
  rw [sortingCost,sortRate,add_mul,mul_assoc (t^2),mul_assoc 12,mul_assoc (3*k)]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (by
    rw [add_mul,mul_assoc,add_mul];omega))

lemma strict (d : 2*k<Q₀) (s : Q₀*w₀ ≤ 2*n) (wp : 0<w₀) : k*w₀<n := by
  have h := Nat.mul_lt_mul_of_pos_right d wp
  rw [mul_assoc] at h;omega

lemma half_cost (d : 2*k ≤ Q₀) (s : Q₀*w₀ ≤ 2*n) : k*w₀ ≤ n := by
  have h := Nat.mul_le_mul_right w₀ d
  rw [mul_assoc] at h;omega

lemma order (lp : 0<L) (r₀ : r+1 ≤ w₀) (error : u ≤ w₀)
    (s : Q₀*w₀ ≤ 2*n) (d : threshold N C L t B₀ q₀ ≤ Q₀) :
    OrderCosts n t r (step L*w₀) (slots q₀ t) q₀ L w₀ (2*w₀) u (offset L w₀) := by
  let k := slots q₀ t
  have g : 2*room k q₀ < Q₀ := by unfold threshold at d;unfold k;omega
  have a : 2*(q₀*sortRate L t k) ≤ Q₀ := by
    rw [← mul_assoc];unfold k;unfold threshold at d;omega
  have wp : 0<w₀ := by omega
  have sc : 4*L < step L := by
    unfold step coefficient
    linarith [Nat.mul_le_mul_left L (show 1 ≤ L from lp)]
  have st := Nat.mul_lt_mul_of_pos_right sc wp
  have x : (4:ℚ)*L*w₀ < ↑(step L*w₀) := by exact_mod_cast st
  have q : (w₀:ℚ) ≤ ↑(2*w₀) := Nat.cast_le.mpr (by omega)
  refine ⟨⟨lp,by omega,by omega,error.trans q,?_⟩,?_,?_,?_,?_,strict g s wp,
    Nat.le_add_right _ _,Nat.le_add_left _ _,?_⟩
  · unfold offset;push_cast;exact le_of_eq (by ring)
  · unfold step
    linarith [Nat.mul_le_mul_left (4*coefficient L) (show 4*w₀+2+2*w₀ ≤ 8*w₀ by omega)]
  · unfold offset;linarith
  · linarith [mul_le_mul_of_nonneg_left error (by positivity : (0:ℚ) ≤ 4*L)]
  · exact lt_of_lt_of_le (by omega : r<w₀) (Nat.le_mul_of_pos_left _ (by omega))
  exact (Nat.mul_le_mul_left q₀ (rate wp (by omega : r ≤ w₀) L t k)).trans
    (by rw [← mul_assoc];exact half_cost a s)

lemma threshold_le (d : threshold N C L t B₀ q₀ ≤ Q₀) :
    gauge N C L t ≤ Q₀ ∧ 2*(6*B₀*t) ≤ Q₀ ∧ 2*(4*B₀*L*t) ≤ Q₀ := by
  unfold threshold at d;constructor
  · omega
  rw [show 2*(6*B₀*t) = 12*B₀*t by ring,show 2*(4*B₀*L*t) = 8*B₀*L*t by ring]
  omega
end CycleLengths.Shorten.Cal
