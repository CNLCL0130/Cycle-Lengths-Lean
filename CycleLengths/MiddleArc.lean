import CycleLengths.SwitchFour
import CycleLengths.ThreeLinks
namespace CycleLengths.Shorten
open Finset SimpleGraph Mesh
variable {V : Type*} {G : SimpleGraph V} {n a b c d e f g h x y i j : ℕ}
  {P : Segment G n} {p q : Bool}

def betweenEnds (x y : ℕ) := if x ≤ y then block x y else (block y x).reverse

lemma between_perm (x y : ℕ) : (betweenEnds x y).Perm (block (min x y) (max x y)) := by
  unfold betweenEnds
  split
  next h => rw [min_eq_left h,max_eq_right h]
  next h =>
    have v := le_of_not_ge h
    rw [min_eq_right v,max_eq_left v]
    exact List.reverse_perm _

lemma transfer_arc (l : x ≤ n) (r : y ≤ n) (u : G.Adj (P.v i) (P.v x))
    (v : G.Adj (P.v j) (P.v y)) : Pass P i j (betweenEnds x y) := by
  unfold betweenEnds
  split
  next h => exact pass_direct h r u v.symm
  next h => exact (pass_direct (le_of_not_ge h) l v u.symm).rev

structure Four (P : Segment G n) (p q : Bool) (a x y d e f g h : ℕ) : Prop where
  order : OrderedEight n a (min x y) (max x y) d e f g h
  outside : Fixed P p q a d e f g h
  left : G.Adj (P.v (middleY p q e f)) (P.v x)
  right : G.Adj (P.v (middleZ p q g h)) (P.v y)

def saving4 (a x y d e f g h : ℕ) :=
  (min x y-a-1)+(d-max x y-1)+(f-e-1)+(h-g-1)

lemma Four.pass (v : Four P p q a x y d e f g h) :
    Pass P (middleY p q e f) (middleZ p q g h) (betweenEnds x y) := by
  have := v.order.chain
  exact transfer_arc (by omega) (by omega) v.left v.right

theorem Four.move (v : Four P p q a x y d e f g h) :
    Reroute P (state4 p q n a d e f g h (betweenEnds x y)) :=
  switch_four v.order v.outside v.pass (between_perm _ _)

theorem Four.save (v : Four P p q a x y d e f g h) :
    saving4 a x y d e f g h ∈ P.savings :=
  by rw [saving4,← count_four v.order v.outside v.pass (between_perm _ _)];exact v.move.attainable

theorem Four.formula (v : Four P p q a x y d e f g h) :
    (saving4 a x y d e f g h : ℤ)+apart x y =
      (d:ℤ)-a-4+((f:ℤ)-e)+((h:ℤ)-g) := by
  have := v.order.chain
  unfold saving4 apart
  omega

theorem alternating_groups (o : OrderedEight n a b c d e f g h)
    (ac : G.Adj (P.v a) (P.v f)) (be : G.Adj (P.v b) (P.v e))
    (ch : G.Adj (P.v c) (P.v h)) (dg : G.Adj (P.v d) (P.v g)) :
    Reroute P (block 0 a++block f g++block d e++block b c++block h n) := by
  have x : Four P false false a b c d e f g h := by
    have t := o.chain
    refine ⟨?_,⟨ac,dg⟩,be.symm,ch.symm⟩
    rwa [min_eq_left (by omega : b ≤ c),max_eq_right (by omega : b ≤ c)]
  have lt := o.chain
  have v := x.move
  rw [betweenEnds,if_pos (by omega : b ≤ c)] at v
  exact v
end CycleLengths.Shorten
