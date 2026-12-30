import CycleLengths.Translate

namespace CycleLengths.Raise
open Mesh Finset
variable {e K R N W L n Q : ℕ} {β p a : ℚ} {P G : Finset Row} {X H : Row}

lemma repr_cell (int : Interval H) (pos : 0<#H) : ∃ i, H = Ico i (i+#H) := by
  obtain ⟨i,j,h⟩ := int
  subst H
  rw [Nat.card_Ico] at *
  exact ⟨i,by rw [Nat.add_sub_of_le (by omega)]⟩

lemma subtotal (be : 0<β) (pe : β*e=1) (ap : 0≤a) (bound : p ≤ 1)
    (tile : Tiling P (range W)) (sub : G ⊆ P) (lost : e*(∑ J ∈ P \ G, #J) ≤ W)
    (credit : ∀ J ∈ G, (p-a)*#J ≤ (Budget.credit X J:ℚ)) :
    p*W ≤ (↑(∑ J ∈ P, Budget.credit X J):ℚ)+(a+β)*W := by
  have bad : (↑(∑ J ∈ P \ G, #J):ℚ) ≤ β*W := by
    have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lost) be.le
    rwa [Nat.cast_mul,← mul_assoc,pe,one_mul] at h
  have main := sum_le_sum credit
  rw [← mul_sum,← Nat.cast_sum,← Nat.cast_sum] at main
  have all := main.trans (Nat.cast_le.mpr (sum_le_sum_of_subset sub))
  have eq : (↑(∑ J ∈ P \ G, #J):ℚ) + ↑(∑ J ∈ G, #J) = W := by
    rw [← Nat.cast_add,sum_sdiff sub,tile.total,card_range]
  have miss := mul_le_mul_of_nonneg_right (show p-a ≤ 1 by linarith)
    (Nat.cast_nonneg (∑ J ∈ P \ G, #J) : (0:ℚ) ≤ _)
  have h := congrArg ((p-a)*·) eq
  dsimp at h
  linarith

def refinement (K L : ℕ) := 2*K*(2*L)

lemma scales (le : N ≤ 2*W) (kp : 0<K) (lp : 6 ≤ L) (ep : 0<e)
    (big : refinement K L * e ≤ N) (fit : 3*N ≤ Q*L)
    (size : W ≤ K*n) (sub : n ≤ W) (wn : W ≤ N) :
    0<n ∧ e ≤ n/L ∧ N ≤ refinement K L*(n/L) ∧ 3*(n/L) ≤ Q := by
  have pl : 0<L := by omega
  have pk : 0<2*K := by omega
  have a : N ≤ 2*K*n := le.trans (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 2 size)
  have h := big.trans a
  rw [refinement,Nat.mul_assoc] at h
  have b := Nat.le_of_mul_le_mul_left h pk
  rw [Nat.mul_assoc] at b
  have t : e ≤ n/L := (Nat.le_div_iff_mul_le pl).mpr (by rw [Nat.mul_comm];omega)
  have pos := (ep.trans_le t).trans_le (Nat.div_le_self _ _)
  refine ⟨pos,t,a.trans ?_,?_⟩
  · rw [refinement,Nat.mul_assoc (2*K)]
    apply Nat.mul_le_mul_left
    have u := Nat.lt_mul_div_succ n pl
    rw [Nat.mul_succ] at u
    have l := Nat.le_mul_of_pos_right L (ep.trans_le t)
    rw [Nat.mul_assoc]
    omega
  apply Nat.le_of_mul_le_mul_right _ pl
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ ((Nat.div_mul_le_self n L).trans (sub.trans wn))).trans fit

structure Scheme (M D L e K m : ℕ) (β : ℚ) : Prop where
  cfg : Settings M D L β
  ep : 0<e
  pe : β*e=1
  kp : 0<K
  subdivide : ∀ W : ℕ, K ≤ W → ∀ S : Finset Row, #S ≤ 2^m*(m+1)*((D+1)*D) →
    ∃ P G, Uniform P G S (range W) K 0 L e β

lemma scheme {M D m : ℕ} (cfg : Settings M D L β) (ep : 0<e) (pe : β*e=1) :
    ∃ K : ℕ, Scheme M D L e K m β := by
  have b : β = 1/e := (eq_div_iff (Nat.cast_pos.mpr ep).ne').mpr pe
  obtain ⟨K,kp,u⟩ := uniform 0 L e (2^m*(m+1)*((D+1)*D)) ep
  rw [← b] at u
  exact ⟨K,cfg,ep,pe,kp,u⟩
end CycleLengths.Raise
