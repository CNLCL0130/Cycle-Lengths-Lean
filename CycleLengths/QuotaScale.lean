import CycleLengths.BoxExit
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


def spread (C L : ℕ) := C*(200+200*L+100*C)
def resolution (C L : ℕ) := 4*spread C L
def scale (C L t : ℕ) := t*resolution C L
def overhead (N C Q : ℕ) := 1+N*(3*C*(Q^2*48))
def gauge (N C L t : ℕ) := 4*scale C L t*overhead N C (scale C L t)

lemma reach_gap (_l : 0<L) (p : 0<d) (a : u ≤ d) (c : v ≤ 2*L*(d:ℚ)) :
    (L:ℚ)*(u+2*(↑(2*d):ℚ)+2)+2*v ≤ ↑(12*L*d) := by
  push_cast
  have i : (1:ℚ) ≤ d := by exact_mod_cast p
  linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℚ) L),
    mul_le_mul_of_nonneg_left i (Nat.cast_nonneg (α:=ℚ) L),Nat.cast_nonneg (α:=ℚ) L]

lemma enough (p : 0<d) (C L) :
    C*(avoidSize C (2*d) (12*L*d)+12*(2*d)+5+d) ≤ spread C L*d := by
  rw [spread,mul_assoc C]
  apply Nat.mul_le_mul_left
  unfold avoidSize
  linarith [Nat.mul_le_mul_left C (show 1 ≤ d from p),Nat.zero_le (L*d),Nat.zero_le (C*d)]

lemma affordable (p : 0<d) (a : u ≤ d) (c : v ≤ 2*L*(d:ℚ)) (C : ℕ) :
    (C:ℚ)*(2*branchError L (2*d) d u v) ≤ ↑(spread C L*d) := by
  unfold branchError spread
  push_cast
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e : (1:ℚ) ≤ d := by exact_mod_cast p
  have l : (0:ℚ) ≤ L := Nat.cast_nonneg _
  linarith [mul_le_mul_of_nonneg_left a l,mul_le_mul_of_nonneg_left e l,
    mul_nonneg l (Nat.cast_nonneg (α:=ℚ) d),
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) C) (Nat.cast_nonneg (α:=ℚ) d)]

lemma scale_pos (c : 0<C) (L) (p : 0<t) : 0<scale C L t := by
  unfold scale resolution spread;positivity

lemma scale_two (c : 0<C) (L t) : 2*t ≤ scale C L t := by
  rw [scale,mul_comm t]
  have h : 0<spread C L := by unfold spread;positivity
  exact Nat.mul_le_mul_right _ (show 2 ≤ resolution C L by unfold resolution;omega)

lemma gauge_size (N C L t) : scale C L t ≤ gauge N C L t := by
  rw [gauge]
  exact le_trans (show scale C L t ≤ 4*scale C L t by omega)
    (Nat.le_mul_of_pos_right _ (by unfold overhead;omega))

lemma quota (cp : 0<C) (lp : 0<L) (p : 0<t) (q : scale C L t ≤ n)
    (rd : r ≤ d) (dp : 0<d) (sz : scale C L t*d ≤ 2*n)
    (a : u ≤ d) (c : v ≤ 2*L*(d:ℚ)) (x : i<t) :
    Quota (tileAt n t i) L C r (2*d) (12*L*d) d u v := by
  have z := (block_size p x ((scale_two cp L t).trans q)).1
  have e : spread C L*d ≤ #(tileAt n t i) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<4*t by omega)
    unfold scale resolution at sz
    unfold tileAt
    linarith
  refine ⟨cp,by omega,?_,reach_gap lp dp a c,(enough dp C L).trans e,
    (affordable dp a c C).trans (Nat.cast_le.mpr e)⟩
  exact rd.trans (Nat.le_mul_of_pos_left _ (by positivity))

lemma factor (p : 0<t) (t₀ : t ≤ n) (sz : n ≤ scale C L t*d) :
    unitWidth n t ≤ 2*resolution C L*d := by
  apply Nat.le_of_mul_le_mul_left _ p
  unfold scale at sz
  linarith [unit_small p t₀]

lemma side (p : 0<Q) (cut : n ≤ Q*d) (budget : 4*Q*overhead N C Q*h ≤ 2*n)
    (hp : 0<h) (z : r ≤ h) : 2*sideLoss N C Q r h ≤ d := by
  have e : sideLoss N C Q r h ≤ overhead N C Q*h := by
    rw [sideLoss,overhead,add_mul,one_mul,mul_assoc N,mul_assoc (3*C),mul_assoc (Q^2)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (by omega)))) _
  apply Nat.le_of_mul_le_mul_left _ p
  linarith [Nat.mul_le_mul_left Q e]
end CycleLengths.Shorten.Cal
