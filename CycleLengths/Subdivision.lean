import CycleLengths.Selection

/-! Lemma 3.7, in reciprocal parameters η = 1/e, ξ = 1/d and u(1/q) = 1/U(q).
A smaller reciprocal cutoff or smaller errors give the corresponding general statement.
The list of candidate mesh denominators is independent of all sets and of N. -/
namespace CycleLengths.Mesh
open Finset

def mesh (B e : ℕ) (U : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2^(B+1)
  | i+1 => let q := mesh B e U i
           q * 2^(4*e*U q+1)

lemma mesh_spec (B e : ℕ) (U : ℕ → ℕ) (i : ℕ) :
    B < mesh B e U i ∧ ∃ j : ℕ, mesh B e U i = 2^j := by
  induction i with
  | zero =>
    rw [mesh]
    exact ⟨lt_trans (Nat.lt_succ_self B) Nat.lt_two_pow_self,_,rfl⟩
  | succ i ih =>
    obtain ⟨le,j,hj⟩ := ih
    rw [mesh]
    refine ⟨le.trans_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))),j+(4*e*U (mesh B e U i)+1),?_⟩
    conv_rhs => rw [Nat.pow_add, ← hj]

lemma telescoping (F : ℕ → ℚ) (a : ℚ) (k : ℕ)
    (pos : 0 ≤ F 0) (bound : F (k+1) ≤ k*a) (ha : 0 < a) :
    ∃ i ≤ k, F (i+1) ≤ F i + a := by
  by_contra! bad
  have u (i : ℕ) (hi : i ≤ k+1) : (i:ℚ)*a ≤ F i := by
    induction i with
    | zero => simpa using pos
    | succ i ih =>
      have l := bad i (by omega)
      have m := ih (by omega)
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add m (le_refl a)).trans l.le
  have v := u (k+1) le_rfl
  rw [Nat.cast_add,Nat.cast_one] at v
  linarith

theorem lemma3_7 (e d B m : ℕ) (U : ℕ → ℕ) (hu : ∀ q, 0<U q) :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, B<q ∧ ∃ j : ℕ, q = 2^j) ∧
      ∀ N : ℕ, 0<N → ∀ S : Finset Row, #S ≤ m →
      ∃ q ∈ Q, d * #(exceptions N q e (U q) S) ≤ N := by
  let k := d*12*e^2*m
  let q := mesh B e U
  refine ⟨(range (k+1)).image q,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mesh_spec _ _ _ _
  intro N hn S hS
  let c := (d:ℚ)*12*e^2
  have cp : 0 ≤ c := by
    unfold c
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (sq_nonneg _)
  let f := fun i => c * E N (q i) S
  have pos : 0 ≤ f 0 := mul_nonneg cp (total_bounds _ _ _).1
  have up : f (k+1) ≤ (k:ℚ)*N := by
    have bound := (total_bounds S N (q (k+1))).2
    have hs : (#S:ℚ) ≤ m := by exact_mod_cast hS
    have ek : (k:ℚ) = c*m := by simp [k,c]
    rw [ek,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_right hs
      (Nat.cast_nonneg _))) cp
  obtain ⟨i,hi,step⟩ := telescoping f N k pos up (Nat.cast_pos.mpr hn)
  refine ⟨q i,mem_image_of_mem _ (mem_range.mpr (by omega)),?_⟩
  let b := 2^(4*e*U (q i)+1)
  have bp : 0<b := Nat.pow_pos (by decide)
  have qp : 0<q i := (Nat.zero_le B).trans_lt (mesh_spec B e U i).1
  have high : 4*e*U (q i) ≤ q i*b :=
    (le_trans (Nat.le_succ _) (Nat.lt_two_pow_self.le)).trans (Nat.le_mul_of_pos_left b qp)
  have diff := total_step hn (hu (q i)) bp qp high S
  have qs : q (i+1) = q i*b := by rw [show q (i+1) = mesh B e U (i+1) from rfl,mesh]
  have z : (d:ℚ) * #(exceptions N (q i) e (U (q i)) S) ≤ (N:ℚ) := by
    apply (mul_le_mul_of_nonneg_left diff (Nat.cast_nonneg d)).trans
    rw [← qs]
    have t : c * E N (q (i+1)) S ≤ c * E N (q i) S + N := step
    unfold c at t
    linarith
  exact_mod_cast z

/-- An explicit interpretation of the exceptional set in the statement. -/
theorem exceptional_iff {N q e u x : ℕ} {S : Finset Row} :
    x ∈ exceptions N q e u S ↔ ∃ X ∈ S, ∃ J, Bad N q e u X J ∧ x ∈ J := by
  classical
  constructor
  · intro h
    obtain ⟨X,hX,t⟩ := mem_biUnion.mp h
    obtain ⟨J,hj,hx⟩ := mem_biUnion.mp t
    exact ⟨X,hX,J,(mem_filter.mp hj).2,hx⟩
  rintro ⟨X,hX,J,b,hx⟩
  exact mem_biUnion.mpr ⟨X,hX,mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨mem_powerset.mpr b.1,b⟩,hx⟩⟩
end CycleLengths.Mesh
