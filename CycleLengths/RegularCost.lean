import CycleLengths.Assemble
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n d k t g m r : ℕ}

lemma capacity_bound (hd : 4 ≤ d) (p : 0<k) (l : d*k*(r+1) ≤ n+1) :
    k*capacity n k r ≤ 3*(n+1) := by
  have u := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k hd)).trans l
  have v := (Nat.mul_div_le (2*(n+1)-1) k).trans (Nat.sub_le _ _)
  unfold capacity unitWidth
  linarith [Nat.zero_le (k*r)]

lemma held_bound (hd : 0<d) (l : d*k*(r+1) ≤ n+1) (a : d*(g+1) ≤ k.sqrt) :
    d*(g*(4*(unitWidth (4*(n+1)) k.sqrt+r))) ≤ 24*(n+1) := by
  have gt : d*g ≤ k.sqrt := (Nat.mul_le_mul_left d (Nat.le_succ _)).trans a
  have kt := Nat.sqrt_le_self k
  have u : k*(r+1) ≤ n+1 :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left k hd)).trans l
  have b := (Nat.mul_le_mul_right (r+1) kt).trans u
  have v := (Nat.mul_div_le (4*(n+1)-1) k.sqrt).trans (Nat.sub_le _ _)
  have m := Nat.mul_le_mul_right (4*(unitWidth (4*(n+1)) k.sqrt+r)) gt
  unfold unitWidth at *
  linarith

lemma cost_long (hd : 4 ≤ d) (p : 0<k) (l : d*k*(r+1) ≤ n+1)
    (a : d*(g+1) ≤ k.sqrt) :
    d*(g*(2*(k.sqrt+1))*capacity n k r) ≤ 12*(n+1) := by
  have gt : d*g ≤ k.sqrt := (Nat.mul_le_mul_left d (Nat.le_succ _)).trans a
  have u : d*g*(2*(k.sqrt+1)) ≤ 4*k := by
    have m := Nat.mul_le_mul_right (2*(k.sqrt+1)) gt
    linarith [Nat.sqrt_le k,Nat.sqrt_le_self k]
  linarith [Nat.mul_le_mul_right (capacity n k r) u,capacity_bound hd p l]

lemma cost_short (l : d*k*(r+1) ≤ n+1) :
    d*((43*k)*(2*(2*(n+1)/room k d+r)+1)) ≤ 87*(n+1) := by
  have small : 172*d*k ≤ room k d := by
    unfold room;linarith [Nat.zero_le (d*k)]
  have m := (Nat.mul_le_mul_right _ small).trans (Nat.mul_div_le (2*(n+1)) (room k d))
  linarith [Nat.zero_le (d*k)]

lemma cost_all (hd : 4 ≤ d) (p : 0<k) (l : d*k*(r+1) ≤ n+1)
    (marks : d*m*(r+1) ≤ n+1) (a : d*(g+1) ≤ k.sqrt) :
    expense n d k r m g ≤ 150*(n+1) := by
  have u := cost_short l
  have v := cost_long hd p l a
  have w := held_bound (by omega : 0<d) l a
  have x : d*g ≤ n+1 :=
    (Nat.mul_le_mul_left d (Nat.le_succ _)).trans (a.trans ((Nat.sqrt_le_self k).trans
      ((Nat.le_mul_of_pos_left k (show 0<d by omega)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos r)).trans l))))
  unfold expense;linarith

lemma group_width (hd : 4 ≤ d) (p : 0<k) (l : d*k*(r+1) ≤ n+1)
    (a : d*(g+1) ≤ k.sqrt) : d*((g+1)*(2*capacity n k r)) ≤ 6*(n+1) := by
  have h := Nat.mul_le_mul_right (capacity n k r) (a.trans (Nat.sqrt_le_self k))
  linarith [capacity_bound hd p l]

lemma exact_scale (hd : 4 ≤ d) (p : 0<k) (l : d*k*(r+1) ≤ n+1)
    (a : d*(g+1) ≤ k.sqrt) :
    d ≤ k/2 ∧ (d/2*g)^2 ≤ k/2 ∧ 44*k+2*(3*k) ≤ 100*(k/2+1) ∧
    2*capacity n k r ≤ unitWidth (3*(n+1)) (k/2) := by
  have lt : d ≤ k.sqrt := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans a
  have sq := Nat.le_sqrt.mp lt
  have z := (Nat.mul_le_mul_right d hd).trans sq
  have x : 2*(d/2*g) ≤ k.sqrt := by
    have b := Nat.mul_le_mul_right g (Nat.mul_div_le d 2)
    linarith
  have b := (Nat.mul_le_mul x x).trans (Nat.sqrt_le k)
  have e : 4*(d/2*g)^2 ≤ k := by linarith
  refine ⟨by omega,by omega,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0<k/2 by omega)
  have u := Nat.mul_le_mul_right (capacity n k r) (Nat.mul_div_le k 2)
  have w := unit_large (n:=3*(n+1)) (show 0<k/2 by omega)
  linarith [capacity_bound hd p l]
end CycleLengths.Arrangement
