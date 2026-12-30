import CycleLengths.Slots
namespace CycleLengths.Raise
open Finset Mesh
variable {ι : Type*} {I : Finset ι} {z : ι → ℕ} {E : ι → Row}
  {M D L e K m k N l o : ℕ} {J X S : Row} {β : ℚ}

lemma Tuning.estimate (u : Tuning k m M D L e K β) {A B W : ℕ} (le : W ≤ N)
    (short : N ≤ W+2*inset N k)
    (ineq : (A:ℚ) ≤ (B:ℚ)+(↑(N-W):ℚ)+(loss D m β+β)*W) :
    k*A ≤ k*B+(m+3)*N+2*k := by
  have kp := u.kp
  have h : k*(N-W) ≤ 2*(N+k) := by
    have l : N-W ≤ 2*inset N k := by omega
    have g := Nat.mul_le_mul_left k l
    rw [Nat.mul_left_comm] at g
    exact g.trans (Nat.mul_le_mul_left _ (inset_spec (by omega : 0<k) N).2)
  have a : (k:ℚ)*(↑(N-W):ℚ) ≤ 2*((N:ℚ)+k) := by exact_mod_cast h
  have c := (mul_le_mul_of_nonneg_right u.cost (Nat.cast_nonneg W)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le)
      (add_nonneg (Nat.cast_nonneg _) zero_le_one))
  have goal : (k:ℚ)*A ≤ k*(B:ℚ)+(m+3:ℚ)*N+2*k := by
    linarith [mul_le_mul_of_nonneg_left ineq (Nat.cast_nonneg k)]
  exact_mod_cast goal

/-- Integer form of Lemma 3.8 for ε = 1/k. The constants K and the lower threshold
are chosen before the data of the cell. The outer uniformity condition is measured
on the whole cell J, and f ≥ ε is written as N ≤ k times the number of leaves. -/
theorem star_estimate [NeZero M] (u : Tuning k m M D L e K β)
    (big : cutoff k m M L e K ≤ N) (cell : J=Ico l (l+N)) (sz : #I ≤ m)
    (total : mass J X I E ≤ N)
    (clean : Clean M (refinement K L) β X J) (rich : N ≤ k*#(J ∩ X))
    (cl : ∀ i ∈ I, Clean M (refinement K L) β (E i) J)
    (ri : ∀ i ∈ I, N ≤ k*#(J ∩ E i))
    (cover : ∀ z, Slots I z l (inset N k) (halfWidth N k m) →
      slide o (attainable M β J X (N-2*inset N k) (halfWidth N k m) (l+N-inset N k) I z E) ⊆ S) :
    ∃ P, Tiling P (Ico o (o+(N-2*inset N k))) ∧ #P ≤ K ∧
      k*mass J X I E ≤ k*(∑ H ∈ P, Budget.credit S H)+(m+3)*N+2*k := by
  obtain ⟨z,r⟩ := allocate l sz (u.width big).2.1
  have p := prepare u big cell r sz total clean rich cl ri
  obtain ⟨P,t,c,h⟩ := lemma3_8 p (cover z r)
  rw [show #J=N by rw [cell,Nat.card_Ico];omega] at h
  exact ⟨P,t,c,u.estimate (by omega) (by omega) h⟩
end CycleLengths.Raise
