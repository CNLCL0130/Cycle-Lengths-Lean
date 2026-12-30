import CycleLengths.Subdivision
import CycleLengths.IntervalSum
import CycleLengths.Budget
namespace CycleLengths.Raise
open Finset Mesh
open scoped Pointwise
variable {t d h m M : ℕ} {β b p q : ℚ} {A B : Row}

/-- M contains every possible index of a subgroup with more than βt elements. -/
def Multiple (M : ℕ) (β : ℚ) := ∀ i : ℕ, 0 < i → β*i < 1 → i ∣ M

lemma factorial (k : ℕ) (pos : 0 < k) : Multiple k.factorial (1 / (k:ℚ)) := by
  intro i hi e
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (Nat.cast_pos.mpr pos),one_mul] at e
  exact Nat.dvd_factorial hi (Nat.le_of_lt (Nat.cast_lt.mp e))

lemma short_gap {a : ℕ} (p : 0 < a) (w : t ≡ a [MOD M]) (bp : 0 ≤ b-β)
    (size : (b-β)*a ≤ 1) : (b-β)*Nat.gcd t M ≤ 1 := by
  have v := w.of_dvd (Nat.gcd_dvd_right t M)
  have u : Nat.gcd t M ∣ a := (Nat.dvd_mod_iff (dvd_refl (Nat.gcd t M))).mp
    (by rw [← show t%Nat.gcd t M = a%Nat.gcd t M from v];exact
      (Nat.dvd_mod_iff (dvd_refl _)).mpr (Nat.gcd_dvd_left _ _))
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_dvd p u)) bp).trans size

lemma large_period (mult : Multiple M β) (ht : 0<t) (hp : 0<h) (div : h ∣ t)
    (high : β*t < (h:ℚ)) (bp : 0 ≤ b-β) (gap : (b-β)*Nat.gcd t M ≤ 1) :
    (b-β)*t ≤ (h:ℚ) := by
  let k := t/h
  have eq : k*h=t := Nat.div_mul_cancel div
  have e : (k:ℚ)*h=t := by exact_mod_cast eq
  have pos : 0 < (h:ℚ) := Nat.cast_pos.mpr hp
  have pk : 0 < k := Nat.pos_of_mul_pos_right (eq.symm ▸ ht : 0 < k*h)
  have sm : β*k < 1 := by
    apply lt_of_mul_lt_mul_right _ pos.le
    rwa [mul_assoc,e,one_mul]
  have le : k ≤ Nat.gcd t M :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left M ht)
      (Nat.dvd_gcd (Nat.div_dvd_of_dvd div) (mult k pk sm))
  have u := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) bp).trans gap
  have v := mul_le_mul_of_nonneg_right u pos.le
  rwa [mul_assoc,e,one_mul] at v

lemma cyclic_gain (mp : 0<m) [NeZero m] (ht : 0<t) (mt : m ∣ t)
    (mult : Multiple M β) (bp : 0 ≤ b-β) (gap : (b-β)*Nat.gcd t M ≤ 1)
    (size : (b-β)*t ≤ (#B:ℚ)) (zero : 0 ∈ B) (gcd : B.gcd id = 1)
    (ub : ∀ x ∈ B, x ≤ m) (ha : A.Nonempty)
    (full : residues m A + residues m B ≠ univ) (be : 0 ≤ β) :
    (#(residues m A):ℚ) + (b-2*β)*t-1 ≤ #(residues m A + residues m B) := by
  have z : 0 ∈ residues m B := mem_image.mpr ⟨0,zero,Nat.cast_zero⟩
  obtain ⟨h,dv,hp,u,_⟩ := lemma3_6 (X:=residues m A) z (Dense.generate mp gcd) (ha.image _) full
  rw [ZMod.card] at dv
  have le : #(residues m A) + h ≤ #(residues m A + residues m B) := by omega
  have lh : (#(residues m A):ℚ) + h ≤ #(residues m A + residues m B) := by exact_mod_cast le
  by_cases high : β*t < (h:ℚ)
  · have v := large_period mult ht hp (dv.trans mt) high bp gap
    have := mul_nonneg be (Nat.cast_nonneg t : 0 ≤ (t:ℚ))
    linarith
  have c := residue_card ub
  have w : #B + #(residues m A) ≤ #(residues m A + residues m B)+h+1 := by omega
  have v : (#B:ℚ) + #(residues m A) ≤ #(residues m A + residues m B)+(h:ℚ)+1 := by
    exact_mod_cast w
  linarith

lemma low_density (mp : 0<m) (ht : 0<t) (mt : m ∣ t) (mult : Multiple M β)
    (bp : 0 ≤ b-β) (gap : (b-β)*Nat.gcd t M ≤ 1)
    (size : (b-β)*t ≤ (#B:ℚ)) (zero : 0 ∈ B) (gcd : B.gcd id = 1)
    (ub : ∀ x ∈ B, x ≤ m) (endB : m ∈ B) (ha : A.Nonempty) (ua : ∀ x ∈ A, x < m)
    (small : (p+b)*t ≤ (m:ℚ)+3*β*t) (err : 1 ≤ β*t)
    (lo : (p-β)*t ≤ (#A:ℚ)) (hi : (#(A+B):ℚ) ≤ (q+β)*(2*t)) :
    p+b/2-5*β ≤ q := by
  letI : NeZero m := ⟨mp.ne'⟩
  have sa : #(residues m A) = #A := by
    apply card_image_of_injOn
    intro x hx y hy e
    have w := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt (ua _ hx),ZMod.val_natCast_of_lt (ua _ hy)] at w
  have c := residue_sum (B:=A) mp zero endB (Subset.refl _)
  rw [add_comm (residues m B),add_comm B A] at c
  have u : (#(residues m A + residues m B):ℚ)+#A ≤ #(A+B) := by exact_mod_cast c
  have tp : 0 < (t:ℚ) := Nat.cast_pos.mpr ht
  have be : 0 ≤ β := by
    by_contra! e
    have := mul_neg_of_neg_of_pos e tp
    linarith
  apply le_of_mul_le_mul_right _ tp
  by_cases all : residues m A + residues m B = univ
  · rw [all,card_univ,ZMod.card] at u
    linarith
  have w := cyclic_gain mp ht mt mult bp gap size zero gcd ub ha all be
  rw [sa] at w
  linarith
end CycleLengths.Raise
