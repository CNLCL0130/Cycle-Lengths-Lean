import CycleLengths.Accumulate
namespace CycleLengths.Links
open Finset SimpleGraph
open scoped Pointwise
universe u

def scale : ℕ := 16^6
def factor : ℕ := 24*scale
def width : ℕ := 10*factor*factor
def cost : ℕ := 2*scale*width

lemma lower_width {x y p : ℕ} (lo : width*p ≤ x)
    (up : x ≤ 6*cost*(y-1)+3*p) : p ≤ factor*y := by
  unfold cost width factor scale at *
  omega

lemma cancel_two {p x y k : ℕ} (hk : p ≤ k*y) (pos : 0 < p) (h : x*y ≤ p*p) :
    x ≤ k*p := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ x*(k*y) := Nat.mul_le_mul_left _ hk
    _ = k*(x*y) := by ring
    _ ≤ k*(p*p) := Nat.mul_le_mul_left _ h
    _ = k*p*p := by ring

lemma cancel_three {p x y z k : ℕ} (hy : p ≤ k*y) (hz : p ≤ k*z)
    (pos : 0 < p) (h : x*(y*z) ≤ p*(p*p)) : x ≤ k*k*p := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos pos)
  calc
    _ ≤ x*((k*y)*(k*z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hy hz)
    _ = k*k*(x*(y*z)) := by ring
    _ ≤ k*k*(p*(p*p)) := Nat.mul_le_mul_left _ h
    _ = k*k*p*(p*p) := by ring

lemma signs {J K H T : Finset ℤ} {p : ℕ} (pos : 0 < p)
    (u : p ≤ factor*#J) (v : p ≤ factor*#K)
    (t : #(T-J) ≤ p) (a : #(J+K) ≤ p) (b : #(J+H) ≤ p) (c : #(K+H) ≤ p) :
    3*(#(T+H)+#(T-H)+#T) < width*p := by
  have tj : #(-T+J) ≤ p := by rw [neg_add_eq_sub,← neg_sub,card_neg];exact t
  obtain ⟨q,r⟩ := three_pairs (-T) J K H p tj a b c
  rw [neg_sub_left,card_neg,add_comm H] at q
  rw [neg_add_eq_sub,← neg_sub,card_neg] at r
  have i := cancel_two u pos q
  have j := cancel_three u v pos r
  have ne : J.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (pos.trans_le u))
  have l : #T ≤ p := (card_le_card_sub_right ne).trans t
  unfold width factor scale at *
  omega

structure Four (R : Row → Row → Prop) (S : Row) (q : ℕ) where
  A : Row
  B : Row
  D : Row
  H : Row
  sa : A ⊆ S
  sb : B ⊆ S
  sd : D ⊆ S
  sh : H ⊆ S
  la : q ≤ #A
  lb : q ≤ #B
  ld : q ≤ #D
  lh : q ≤ #H
  ab : R A B
  ad : R A D
  ah : R A H
  bd : R B D
  bh : R B H
  dh : R D H

lemma four {R : Row → Row → Prop} {S : Row} {q : ℕ} (g : Chain R S q 4) :
    Nonempty (Four R S q) := by
  obtain ⟨l,hl,p,m⟩ := g
  match l with
  | A :: B :: D :: H :: l =>
    simp only [List.pairwise_cons,List.forall_mem_cons] at p
    have a := m A (by simp)
    have b := m B (by simp)
    have d := m D (by simp)
    have h := m H (by simp)
    exact ⟨⟨A,B,D,H,a.1,b.1,d.1,h.1,a.2,b.2,d.2,h.2,p.1.1,p.1.2.1,p.1.2.2.1,
      p.2.1.1,p.2.1.2.1,p.2.2.1.1⟩⟩
  | [] | [_] | [_,_] | [_,_,_] => simp at hl

namespace Tracks
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {C : Tracks G a b}
    {m : ℕ} {S T U : Row} {f : ℕ → ℕ} {J K : Finset ℤ}

lemma sum_count (h : C.Fits S f) : #(sums S f) ≤ #(C.P.joined C.Q) := by
  have j : C.Allows ∅ f {0} := zero_allows
  exact (card_le_card_sub_right (singleton_nonempty (0:ℤ))).trans
    (sums_bound h j (by intro i hi; simp at hi))

lemma two_savings (h : C.Fits U f) (hu : U.Nonempty)
    (j : C.Allows S f J) (k : C.Allows T f K)
    (d : Before f S T) (g : Before f S U) (e : Before f T U) (nt : T.Nonempty) :
    #(J+K) ≤ #(C.P.joined C.Q) := by
  have sep : Before f (S ∪ T) U := by
    intro i hi
    rcases mem_union.mp hi with p|p
    · exact g _ p
    exact e _ p
  exact (card_le_card_sub_left (show (sums U f).Nonempty from hu.image _)).trans
    (sums_bound h (j.add k d nt) sep)

lemma ascending (ih : InductiveBound.{u} m cost) (sz : #S ≤ m) (h : C.Fits S f)
    (sp : Spaced S) (pos : 0 < #(C.P.joined C.Q))
    (g : Four (Before f) S (width * #(C.P.joined C.Q))) : False := by
  let p := #(C.P.joined C.Q)
  have wp : 0 < width*p := Nat.mul_pos (by decide) pos
  have nh := card_pos.mp (wp.trans_le g.lh)
  have nd := card_pos.mp (wp.trans_le g.ld)
  have nb := card_pos.mp (wp.trans_le g.lb)
  have small (X : Row) (s : X ⊆ S) (d : Before f X g.H) : #X < m := by
    obtain ⟨x,hx⟩ := nh
    have v : x ∉ X := fun t => (lt_irrefl x) (d x t x hx).1
    exact (card_lt_card ((ssubset_iff_of_subset s).mpr ⟨x,g.sh hx,v⟩)).trans_le sz
  have asc (X : Row) (s : X ⊆ S) (d : Before f X g.H) := accumulate ih (small X s d)
    (h.sub s) (fun _ x _ y => sp _ (s x) _ (s y))
  obtain ⟨J,j,u,_⟩ := asc _ g.sa g.ah
  obtain ⟨K,k,v,_⟩ := asc _ g.sb g.bh
  obtain ⟨H,e,_,w⟩ := asc _ g.sd g.dh
  have l := sum_count (h.sub g.sa)
  have r := sum_count (h.sub g.sb)
  have low : p ≤ factor*#J := lower_width g.la (by unfold p;omega)
  have high : p ≤ factor*#K := lower_width g.lb (by unfold p;omega)
  have bound := signs pos low high (sums_bound (h.sub g.sd) j g.ad)
    (two_savings (h.sub g.sh) nh j k g.ab g.ah g.bh nb)
    (two_savings (h.sub g.sh) nh j e g.ad g.ah g.dh nd)
    (two_savings (h.sub g.sh) nh k e g.bd g.bh g.dh nd)
  exact (not_lt_of_ge (g.ld.trans w)) bound
end Tracks
end CycleLengths.Links
