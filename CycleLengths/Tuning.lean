import CycleLengths.StarSum
namespace CycleLengths.Raise
open Finset Mesh
variable {k m M D L e K N : ℕ} {β : ℚ}

structure Tuning (k m M D L e K : ℕ) (β : ℚ) : Prop where
  plan : Scheme M D L e K m β
  kp : 11 ≤ k
  mp : 0 < m
  lambda : L = 1000*m*k
  seed : 2*β*D ≤ 1/(k:ℚ)-β
  high : 12*β ≤ 1/(k:ℚ)
  cap : 1/(D:ℚ)+3*β ≤ 1/(k:ℚ)
  cost : (loss D m β+β)*k ≤ (m:ℚ)+1

theorem choose_parameters (kp : 11 ≤ k) (mp : 0<m) :
    let D := 4*k
    let e := 100*D*k
    ∃ K, Tuning k m e.factorial D (1000*m*k) e K (1/e) := by
  let D := 4*k
  let e := 100*D*k
  let β := (1:ℚ)/e
  have dp : 0<D := by unfold D;omega
  have k0 : 0<k := by omega
  have ep : 0<e := Nat.mul_pos (by omega) k0
  have lp : 6≤1000*m*k := by have := Nat.le_mul_of_pos_right (1000*m) k0;omega
  have be : 0<β := one_div_pos.mpr (Nat.cast_pos.mpr ep)
  have pe : β*e=1 := div_mul_cancel₀ _ (Nat.cast_pos.mpr ep).ne'
  have cfg : Settings e.factorial D (1000*m*k) β :=
    ⟨Nat.factorial_pos _,dp,lp,be,factorial e ep⟩
  obtain ⟨K,sc⟩ := scheme (m:=m) cfg ep pe
  have d : (1:ℚ)≤D := by exact_mod_cast dp
  have u := mul_le_mul_of_nonneg_right d be.le
  have a : 1/(k:ℚ)=100*D*β := by
    apply (div_eq_iff (Nat.cast_pos.mpr k0).ne').mpr
    have h : (e:ℚ) = 100*D*k := by simp [e]
    rw [h] at pe
    linarith
  have v : 4*(1/(D:ℚ))=1/(k:ℚ) := by
    rw [← mul_div_assoc,mul_one,div_eq_div_iff (Nat.cast_pos.mpr dp).ne' (Nat.cast_pos.mpr k0).ne']
    simp [D]
  change ∃ K, Tuning k m e.factorial D (1000*m*k) e K β
  refine ⟨K,sc,kp,mp,rfl,by linarith,by linarith,by linarith,?_⟩
  have b := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg m : (0:ℚ) ≤ m)
  have c := mul_nonneg (Nat.cast_nonneg m) be.le
  have l : loss D m β+β ≤ ((m:ℚ)+1)*(1/k) := by
    rw [a,loss]
    linarith
  exact (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _)).trans
    (by rw [mul_assoc,div_mul_cancel₀ _ (Nat.cast_pos.mpr k0).ne',mul_one])

def inset (N k : ℕ) := (N+k-1)/k
def halfWidth (N k m : ℕ) := N/(4*m*k)
def cutoff (k m M L e K : ℕ) := refinement K L * e + M*e + 2*K + 4*m*k

lemma inset_spec (p : 0<k) (N : ℕ) : N ≤ k*inset N k ∧ k*inset N k ≤ N+k := by
  have a := Nat.mul_div_le (N+k-1) k
  have b := Nat.lt_mul_div_succ (N+k-1) p
  rw [Nat.mul_succ] at b
  unfold inset
  omega

lemma inset_small (p : 11 ≤ k) (l : k ≤ N) : 4*inset N k ≤ N := by
  have h := (inset_spec (by omega : 0<k) N).2
  have b := Nat.mul_le_mul_right (inset N k) p
  omega

lemma half_width (kp : 0<k) (mp : 0<m) (l : 4*m*k ≤ N) :
    0<halfWidth N k m ∧ m*(2*halfWidth N k m+1) ≤ inset N k ∧
      3*N ≤ halfWidth N k m*(1000*m*k) := by
  let Q := halfWidth N k m
  have p : 0<4*m*k := Nat.mul_pos (by omega) kp
  have a : 0<Q := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have b : 4*m*k*Q ≤ N := Nat.mul_div_le _ _
  have c : N < 4*m*k*(Q+1) := Nat.lt_mul_div_succ N p
  have d := Nat.le_mul_of_pos_right (4*m*k) a
  have h := (inset_spec kp N).1
  refine ⟨a,Nat.le_of_mul_le_mul_left ?_ kp,?_⟩
  · change k*(m*(2*Q+1)) ≤ _
    linarith
  change 3*N ≤ Q*(1000*m*k)
  linarith
end CycleLengths.Raise
