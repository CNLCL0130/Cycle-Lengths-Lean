import CycleLengths.Outlets
namespace CycleLengths.Shorten
open Finset SimpleGraph Mesh
variable {V : Type*} {G : SimpleGraph V} {n a b d e k g h x y z N r : ℕ} {P : Segment G n}
    {L : List ℕ} {T S D F X Y Z : Row} {p q : Bool} {f : ℕ → ℕ} {A B : Tip → Prop} {u : Tip → ℕ}
    {R : Ribbon P x y z} {i j : Tip} {U : ℕ → ℕ → Prop}

def Isometric (R : Ribbon P x y z) :=
  (∀ i ≤ x, ∀ j ≤ x, apart (R.X.v i) (R.X.v j)=apart i j) ∧
  (∀ i ≤ y, ∀ j ≤ y, apart (R.Y.v i) (R.Y.v j)=apart i j) ∧
  (∀ i ≤ z, ∀ j ≤ z, apart (R.Z.v i) (R.Z.v j)=apart i j)

lemma Isometric.swap (m : Isometric R) : Isometric R.swap := ⟨m.1,m.2.2,m.2.1⟩

lemma Aligned.iso (v : Aligned R L X Y Z p q a d e k g h) : Isometric R :=
  ⟨fun _ t _ l => v.first.isometry t l,fun _ t _ l => v.second.isometry t l,
    fun _ t _ l => v.third.isometry t l⟩

structure Display (R : Ribbon P x y z) (T : Row) (f : ℕ → ℕ) (A B : Tip → Prop)
    (u : Tip → ℕ) : Prop where
  iso : Isometric R
  left : Outlets R T f A B u
  right : Outlets R.swap T f B A u

lemma Display.swap (v : Display R T f A B u) : Display R.swap T f B A u :=
  ⟨v.iso.swap,v.right,v.left⟩

lemma Selected.display (t : Selected P T f L X Y Z A B p q a d e k g h)
    (v : Aligned R L X Y Z p q a d e k g h) (w : Wired P T f) :
    Display R T f A B (locate T f L a) :=
  ⟨v.iso,t.one.outlets w v.first v.second,t.two.outlets (R:=R.swap) w v.first v.third⟩

lemma Display.box (t : Display R T f A B u) (ne : ∃ i, A i)
    (m : ∀ i ∈ F, ∃ e, A (i,e)) :
    ∃ l r c d e g, R.Box l r ∧ R.InBox l r F f ∧ R.swap.link c d ∧ c<l ∧
      R.swap.link e g ∧ r<e := by
  obtain ⟨c,d,v,_,p⟩ := t.right.low
  obtain ⟨e,g,w,_,q⟩ := t.right.high
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,z,_,_⟩ := t.left.each _ hi
  have y' := z.2.2.1
  have r : e<x := w.2.1
  have := p _ (.inr hi)
  have := q _ (.inr hi)
  refine ⟨c+1,e-1,c,d,e,g,⟨by omega,by omega,by omega,by omega⟩,?_,v,by omega,w,by omega⟩
  intro a ha
  obtain ⟨b,hb⟩ := m a ha
  obtain ⟨k,t',s,r'⟩ := t.left.each _ hb
  have := q _ (.inr hb)
  exact ⟨_,_,p _ (.inr hb),by omega,t',by rw [s,r'];exact site_edge T f (a,b)⟩

lemma Display.count (t : Display R T f A B u) (ne : ∃ i, A i)
    (m : ∀ i ∈ F, ∃ e, A (i,e)) (v : R.Table N S) : #F ≤ 2*Links.cost*#S := by
  obtain ⟨_,_,_,_,_,_,q,k,l,h,_,_⟩ := t.box ne m
  exact q.count k l h v

lemma Display.unit (t : Display R T f A B u) (ne : ∃ i, A i) (m : ∀ i ∈ F, ∃ e, A (i,e))
    (v : R.Offers N U) (s : F ⊆ T) (cap : ∀ i, #(heads T f {i}) ≤ r)
    (big : 10*(r+1) ≤ #F) : Two U 1 := by
  obtain ⟨_,_,_,_,_,_,q,k,l,h,w,p⟩ := t.box ne m
  exact q.unit k l h w p v s cap big

lemma Display.same (t : Display R T f A B u) (v : R.Offers N U) (hi : A i) (hj : A j) :
    Two U (apart (site T f i) (site T f j)) ∧ Two U (apart (dest T f i) (dest T f j)) := by
  obtain ⟨l,p,ei,fi⟩ := t.left.each _ hi
  obtain ⟨m,q,ej,fj⟩ := t.left.each _ hj
  obtain ⟨_,_,s,_,a⟩ := t.right.low
  obtain ⟨_,_,r,_,b⟩ := t.right.high
  have k := (a _ (.inr hi)).le
  have k' := (a _ (.inr hj)).le
  have w := (b _ (.inr hi)).le
  have w' := (b _ (.inr hj)).le
  rw [← ei,← ej,← fi,← fj,t.iso.1 _ p.2.1.le _ q.2.1.le,
    t.iso.2.1 _ p.2.2.1.le _ q.2.2.1.le]
  constructor
  · rcases le_total (u i) (u j) with h|h
    · rw [show apart (u i) (u j)=u j-u i by unfold apart;omega]
      exact v.same_side p q s r k h w'
    rw [show apart (u i) (u j)=u i-u j by unfold apart;omega]
    exact v.same_side q p s r k' h w
  rcases le_total l m with h|h
  · rw [show apart l m=m-l by unfold apart;omega]
    exact v.target_side p q s r h k k' w w'
  rw [show apart l m=l-m by unfold apart;omega]
  exact v.target_side q p s r h k' k w' w

lemma Display.cross (t : Display R T f A B u) (v : R.Offers N U) (hi : A i) (hj : B j) :
    Two U (apart (site T f i) (site T f j)) := by
  obtain ⟨_,p,ei,_⟩ := t.left.each _ hi
  obtain ⟨_,q,ej,_⟩ := t.right.each _ hj
  change R.X.v (u j)=_ at ej
  rw [← ei,← ej,t.iso.1 _ p.2.1.le _ q.2.1.le]
  rcases le_total (u i) (u j) with h|h
  · obtain ⟨_,_,s,_,a⟩ := t.right.low
    obtain ⟨_,_,r,_,b⟩ := t.left.high
    rw [show apart (u i) (u j)=u j-u i by unfold apart;omega]
    exact v.cross_side p r s q (a _ (.inr hi)).le h (b _ (.inr hj)).le
  obtain ⟨_,_,s,_,a⟩ := t.left.low
  obtain ⟨_,_,r,_,b⟩ := t.right.high
  rw [show apart (u i) (u j)=u i-u j by unfold apart;omega]
  exact v.swap.cross_side q r s p (a _ (.inr hj)).le h (b _ (.inr hi)).le
end CycleLengths.Shorten
