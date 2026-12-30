import CycleLengths.Strand
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph Links
variable {V : Type*} {G : SimpleGraph V} {n a b c d e f g h i j k l x y z : ℕ}
  {P : Segment G n} {L : List ℕ} {p q : Bool}

def arcIn (X : Segment (indexGraph P) x) (a b w : ℕ) :=
  ∃ t ≤ x, a ≤ t ∧ t ≤ b ∧ X.v t=w

lemma Strand.arc (X : Segment (indexGraph P) x) (l : a ≤ b) (u : b ≤ x) :
    Strand P (X.v a) (X.v b) (b-a+1) (arcIn X a b) := by
  obtain ⟨w,g,e,h⟩ := X.straight l u
  apply Strand.of_walk g e
  intro i hi
  obtain ⟨t,m,⟨r,s⟩,b⟩ := h i hi
  exact ⟨t,m,r,s,b⟩

lemma Strand.middle (X : Segment (indexGraph P) x) (l : a ≤ x) (u : b ≤ x) :
    Strand P (X.v a) (X.v b) (apart a b+1) (arcIn X (min a b) (max a b)) := by
  rcases le_total a b with e|e
  · rw [min_eq_left e,max_eq_right e,apart,Nat.sub_eq_zero_of_le e,zero_add]
    exact Strand.arc X e u
  rw [min_eq_right e,max_eq_left e,apart,Nat.sub_eq_zero_of_le e,add_zero]
  exact (Strand.arc X e l).rev

def Separate (X : Segment (indexGraph P) x) (Y : Segment (indexGraph P) y) :=
  ∀ i ≤ x, ∀ j ≤ y, X.v i ≠ Y.v j

lemma Separate.symm {X : Segment (indexGraph P) x} {Y : Segment (indexGraph P) y}
    (h : Separate X Y) : Separate Y X := fun _ a _ b => (h _ b _ a).symm

lemma Separate.arc {X : Segment (indexGraph P) x} {Y : Segment (indexGraph P) y}
    (h : Separate X Y) {w} (u : arcIn X a b w) (v : arcIn Y c d w) : False := by
  obtain ⟨i,hi,_,_,rfl⟩ := u
  obtain ⟨j,hj,_,_,e⟩ := v
  exact h i hi j hj e.symm

lemma arcIn.disjoint {X : Segment (indexGraph P) x} {w} (l : b<c)
    (u : arcIn X a b w) (v : arcIn X c d w) : False := by
  obtain ⟨i,hi,_,t,rfl⟩ := u
  obtain ⟨j,hj,p,_,e⟩ := v
  have := X.inj _ _ hj hi e
  omega

structure Ribbon (P : Segment G n) (x y z : ℕ) where
  X : Segment (indexGraph P) x
  Y : Segment (indexGraph P) y
  Z : Segment (indexGraph P) z
  xy : Separate X Y
  xz : Separate X Z
  yz : Separate Y Z

namespace Ribbon
variable {R : Ribbon P x y z}

def swap (R : Ribbon P x y z) : Ribbon P x z y := ⟨R.X,R.Z,R.Y,R.xz,R.xy,R.yz.symm⟩

def openAt (R : Ribbon P x y z) (w : ℕ) :=
  (∃ i, 0 < i ∧ i<x ∧ R.X.v i=w) ∨ (∃ j<y, R.Y.v j=w) ∨ (∃ j<z, R.Z.v j=w)

def Contains (R : Ribbon P x y z) (L : List ℕ) :=
  ∀ w, R.openAt w → w ≠ R.Y.v 0 → w ≠ R.Z.v 0 → w ∈ L

lemma Contains.swap (t : R.Contains L) : R.swap.Contains L := by
  intro w h a b
  exact t _ (h.imp_right Or.symm) b a

def link (R : Ribbon P x y z) (i j : ℕ) :=
  0 < i ∧ i<x ∧ j<y ∧ G.Adj (P.v (R.X.v i)) (P.v (R.Y.v j))

def Path (R : Ribbon P x y z) (l : ℕ) := Strand P (R.Y.v 0) (R.Z.v 0) l R.openAt

lemma Path.swap (h : R.Path l) : R.swap.Path l := by
  apply h.rev.relax rfl
  intro w hw
  exact hw.imp_right Or.symm

lemma direct (u : R.link a b) (v : R.swap.link c d) :
    R.Path (b+d+apart a c+3) := by
  obtain ⟨a₁,a₂,b₁,t⟩ := u
  change 0<c ∧ c<x ∧ d<z ∧ G.Adj (P.v (R.X.v c)) (P.v (R.Z.v d)) at v
  obtain ⟨c₁,c₂,d₁,s⟩ := v
  have r := (Strand.arc R.Y (Nat.zero_le b) b₁.le).connect t.symm
    (Strand.middle R.X a₂.le c₂.le) (fun _ => R.xy.symm.arc)
  apply (r.connect s (Strand.arc R.Z (Nat.zero_le d) d₁.le).rev ?_).relax (by omega)
  · intro w hw
    rcases hw with (⟨i,_,_,h,e⟩|⟨i,_,l,r,e⟩)|⟨i,_,_,h,e⟩
    · exact .inr (.inl ⟨i,h.trans_lt b₁,e⟩)
    · exact .inl ⟨i,by omega,by omega,e⟩
    exact .inr (.inr ⟨i,h.trans_lt d₁,e⟩)
  intro w hw g
  exact hw.elim (fun a => R.yz.arc a g) (fun a => R.xz.arc a g)

def Anchors (R : Ribbon P x y z) (p q : Bool) (e f g h : ℕ) :=
  R.Y.v 0=middleY p q e f ∧ R.Z.v 0=middleZ p q g h

lemma Path.attains (v : R.Path l) (size : 3 ≤ l) (u : R.Contains L)
    (a : R.Anchors p q e f g h) :
    ∃ s, Obtainable P p q e f g h L s ∧ s+l=L.length+2 := by
  obtain ⟨M,m,c,w,y⟩ := v.toPass size u
  rw [a.1,a.2] at w
  have := (m.subperm c).length_le
  exact ⟨L.length-M.length,⟨M,⟨m,c,w⟩,by omega⟩,by omega⟩
end Ribbon
end CycleLengths.Shorten
