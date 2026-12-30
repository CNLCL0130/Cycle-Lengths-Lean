import CycleLengths.RibbonSums
namespace CycleLengths.Shorten.Ribbon
open Finset Mesh SimpleGraph Links
variable {V : Type*} {G : SimpleGraph V} {n a b c d e f g h i j k l x y z N : ℕ}
    {P : Segment G n} {R : Ribbon P x y z} {S : Mesh.Row} {U : ℕ → ℕ → Prop}

def both (R : Ribbon P x y z) (a b : ℕ) (w : ℕ) :=
  arcIn R.X a b w ∨ arcIn R.Y 0 (y-1) w

lemma both.sub (p : 0<a) (q : b<x) (r : 0<y) {w : ℕ} (t : R.both a b w) : R.openAt w := by
  rcases t with ⟨i,_,u,v,m⟩|⟨i,_,_,v,m⟩
  · exact .inl ⟨i,by omega,by omega,m⟩
  exact .inr (.inl ⟨i,by omega,m⟩)

lemma extend_leg {i : ℕ}
    (leg : Strand P (R.Y.v 0) (R.X.v i) k (R.both a b))
    (used : 0<a) (high : b<x) (full : 0<y)
    (edge : (indexGraph P).Adj (R.X.v i) (R.X.v j))
    (tail : Strand P (R.X.v j) (R.X.v c) l (arcIn R.X e f))
    (low : 0<e) (up : f<x) (dis : f<a ∨ b<e)
    (link : R.swap.link c d) :
    R.Path (k+l+(d+1)) := by
  change 0<c ∧ c<x ∧ d<z ∧ G.Adj (P.v (R.X.v c)) (P.v (R.Z.v d)) at link
  obtain ⟨_,_,dz,t⟩ := link
  have v := leg.connect edge tail (by
    intro w p q
    rcases p with p|p
    · exact dis.elim (fun h => arcIn.disjoint h q p) (fun h => arcIn.disjoint h p q)
    exact R.xy.arc q p)
  have m := v.connect t (Strand.arc R.Z (Nat.zero_le d) dz.le).rev (by
    intro w p q
    rcases p with (p|p)|p
    · exact R.xz.arc p q
    · exact R.yz.arc p q
    exact R.xz.arc p q)
  apply m.relax (by omega)
  intro w p
  rcases p with (p|⟨i,_,l,r,v⟩)|⟨i,_,l,r,v⟩
  · exact both.sub used high full p
  · exact .inl ⟨i,by omega,by omega,v⟩
  exact .inr (.inr ⟨i,by omega,v⟩)

structure Box (R : Ribbon P x y z) (a b : ℕ) : Prop where
  low : 0<a
  high : b<x
  order : a ≤ b
  positive : 0<y

def Box.tracks (u : R.Box a b) : Tracks (indexGraph P) (b-a) (y-1) :=
  (show Tracks (indexGraph P) x y from ⟨R.X,R.Y,R.xy⟩).box (j:=0) (s:=y-1) u.order u.high.le
    (Nat.zero_le _) (Nat.sub_le y 1) false false

lemma Box.joined (u : R.Box a b) (m : k ∈ u.tracks.P.joined u.tracks.Q) :
    Strand P (R.Y.v 0) (R.X.v a) (k+1) (R.both a b) := by
  have v : Strand P (u.tracks.P.v 0) (u.tracks.Q.v 0) (k+1) (R.both a b) := by
    apply Strand.joined m
    · intro i hi
      have g := coord_bounds u.order false hi
      exact .inl ⟨_,g.2.trans u.high.le,g.1,g.2,rfl⟩
    intro i hi
    exact .inr ⟨i,by omega,Nat.zero_le _,hi,by change R.Y.v i=R.Y.v (0+i);rw [Nat.zero_add]⟩
  change Strand P (R.X.v (a+0)) (R.Y.v 0) _ _ at v
  exact v.rev

lemma Box.joined_rev (u : R.Box a b) (m : k ∈ u.tracks.reverseFirst.P.joined u.tracks.reverseFirst.Q) :
    Strand P (R.Y.v 0) (R.X.v b) (k+1) (R.both a b) := by
  have v : Strand P (u.tracks.reverseFirst.P.v 0) (u.tracks.reverseFirst.Q.v 0) (k+1) (R.both a b) := by
    apply Strand.joined m
    · intro i hi
      have g := coord_bounds u.order false (Nat.sub_le (b-a) i)
      exact .inl ⟨_,g.2.trans u.high.le,g.1,g.2,rfl⟩
    intro i hi
    exact .inr ⟨i,by omega,Nat.zero_le _,hi,by change R.Y.v i=R.Y.v (0+i);rw [Nat.zero_add]⟩
  change Strand P (R.X.v (a+(b-a-0))) (R.Y.v 0) _ _ at v
  rw [Nat.sub_zero,Nat.add_sub_of_le u.order] at v
  exact v.rev

theorem Box.left_path (u : R.Box a b) (v : R.swap.link c d) (l : c<a)
    (m : k ∈ u.tracks.P.joined u.tracks.Q) : R.Path (k+1+(a-c)+(d+1)) := by
  have r := u.order
  have h := u.high
  have p := v.1
  have t := (Strand.arc R.X (show c ≤ a-1 by omega) (by omega)).rev
  have e := (R.X.edge (a-1) (by omega)).symm
  rw [Nat.sub_add_cancel u.low] at e
  have w := extend_leg (u.joined m) u.low h u.positive e t p (by omega) (.inl (by omega)) v
  rwa [show a-1-c+1=a-c by omega] at w

theorem Box.right_path (u : R.Box a b) (v : R.swap.link c d) (l : b<c)
    (m : k ∈ u.tracks.reverseFirst.P.joined u.tracks.reverseFirst.Q) :
    R.Path (k+1+(c-b)+(d+1)) := by
  have h : c<x := v.2.1
  have t := Strand.arc R.X (show b+1 ≤ c from l) h.le
  have w := extend_leg (u.joined_rev m) u.low u.high u.positive (R.X.edge _ u.high)
    t (by omega) h (.inr (Nat.lt_succ_self _)) v
  rwa [show c-(b+1)+1=c-b by omega] at w
end CycleLengths.Shorten.Ribbon
