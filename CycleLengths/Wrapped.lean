import CycleLengths.Partition
namespace CycleLengths.Arrangement
open Finset SimpleGraph Mesh Segment
variable {V : Type*} {G : SimpleGraph V} {n h m l g : ℕ} {P : Segment G n} {K : Row}
    {Y Z : Slice n} {I J A B C : Finset (Slice n)} {X D : Duo n}

/-- A layout whose outermost nontrivial group can be extended. -/
def Wrapped (P : Segment G n) (K : Row) (h : ℕ) (Y : Slice n) (I : Finset (Slice n))
    (m l g : ℕ) :=
  ∃ Z W J a b c d e, P.Layout K h Z J a b e ∧ P.Band K h Z Y W c d ∧ Disjoint W J ∧
    0<d ∧ I=W ∪ J ∧ m=a+c ∧ l=b+d ∧ g=e+1

structure Flank (Y Z : Slice n) (I A B J : Finset (Slice n)) : Prop where
  left : FitsGap A Y.lo Z.lo
  right : FitsGap B Z.hi Y.hi
  far : Disjoint A B
  cen : Disjoint (A ∪ B) J
  parts : I=(A ∪ B) ∪ J

def Around (X D : Duo n) := X.L.hi<D.L.lo ∧ D.R.hi<X.R.lo
def BeforePair (X D : Duo n) := X.R.hi<D.L.lo
def Padded (P : Segment G n) (K : Row) (h : ℕ) (Y : Slice n) (I : Finset (Slice n))
    (X : Duo n) (m l g : ℕ) :=
  ∃ A B J, Flank Y X.outer I A B J ∧ Wrapped P K h X.outer J m l g

lemma Wrapped.finish (v : Wrapped P K h Y I m l g) : P.Layout K h Y I m l g := by
  obtain ⟨_,_,_,_,_,_,_,_,p,q,d,t,rfl,rfl,rfl,rfl⟩ := v
  exact p.nest q d t

lemma Wrapped.beginGroup (p : P.Layout K h X.inner I m l g) (v : P.Live X K h) :
    Wrapped P K h X.outer I (X.count K+m) (l+1) (g+1) := by
  have b : P.Band K h X.inner X.outer ∅ (X.count K) 1 := by
    simpa using (Band.step (Band.base (P:=P) (K:=K) (h:=h) (Y:=X.inner)) X v ∅ ∅
      ⟨le_rfl,by simp⟩ ⟨le_rfl,by simp⟩ (by simp) (by simp) (by simp))
  exact ⟨_,_,_,_,_,_,_,_,p,b,by simp,by decide,by simp,Nat.add_comm _ _,rfl,rfl⟩

lemma Flank.surround (z : Flank Y Z I A B J) (p : P.Layout K h Z J m l g) :
    P.Layout K h Y I m l g := by
  let a : Slice n := ⟨Y.lo,Z.lo,z.left.1,Z.order.trans Z.bound⟩
  let b : Slice n := ⟨Z.hi,Y.hi,z.right.1,Y.bound⟩
  have f : P.Layout K h a A 0 0 0 := .flat z.left
  have t : P.Layout K h b B 0 0 0 := .flat z.right
  have y := z.cen.mono_left (show A ⊆ A ∪ B from subset_union_left)
  have l := z.cen.mono_left (show B ⊆ A ∪ B from subset_union_right)
  have d := disjoint_union_right.mpr ⟨z.far,y⟩
  let c : Slice n := ⟨Z.lo,Y.hi,Z.order.trans z.right.1,Y.bound⟩
  have h := p.join (Z:=c) t l.symm le_rfl le_rfl le_rfl
  have q := f.join (Z:=Y) h (show Disjoint A (J ∪ B) from by rw [union_comm];exact d)
    le_rfl le_rfl le_rfl
  rw [z.parts,union_assoc,union_comm B J]
  simpa using q

lemma Padded.finish (v : Padded P K h Y I X m l g) : P.Layout K h Y I m l g := by
  obtain ⟨_,_,_,q,w⟩ := v
  exact q.surround w.finish

lemma Padded.add (v : Padded P K h X.inner I D m l g) (a : Around X D) (t : P.Live X K h) :
    Wrapped P K h X.outer I (X.count K+m) (l+1) g := by
  obtain ⟨A,B,_,s,Z,W,J,_,_,_,d,_,q,u,z,pos,rfl,rfl,rfl,rfl⟩ := v
  have r := s.cen.mono_right (show W ⊆ W ∪ J from subset_union_left)
  have p := s.cen.mono_right (show J ⊆ W ∪ J from subset_union_right)
  have k := u.step X t A B s.left s.right (fun _ => a) s.far r
  exact ⟨Z,_,J,_,_,_,_,_,q,k,disjoint_union_left.mpr ⟨p,z⟩,Nat.succ_pos d,
    s.parts.trans (union_assoc _ _ _).symm,by omega,by omega,rfl⟩
end CycleLengths.Arrangement
