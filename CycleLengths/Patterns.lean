import CycleLengths.Windows
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι : Type*} {P Q A B : ι → Prop} {X Y U V : ι → ℕ} {o : Bool × Bool} {a b : ι × ι}

def fitsPair (P Q : ι → Prop) (a : ι × ι) := P a.1 ∧ Q a.2

def Pattern (P Q A B : ι → Prop) (X Y : ι → ℕ) :=
  (∃ i, A i) ∧ (∃ i, B i) ∧ (∀ i, A i → P i) ∧ (∀ i, B i → Q i) ∧
  ∃ o a b c d, fitsPair P Q a ∧ fitsPair P Q b ∧ fitsPair P Q c ∧ fitsPair P Q d ∧
    groupStep X Y o a b ∧ groupStep X Y o c d ∧
    ∀ i, A i → ∀ j, B j → groupStep X Y o b (i,j) ∧ groupStep X Y o (i,j) c

lemma groupStep.swap (s : groupStep X Y o a b) :
    groupStep X Y o.swap a.swap b.swap := by
  simp only [groupStep,Prod.fst_swap,Prod.snd_swap,max_comm (X a.2),min_comm (X b.2)]
  exact ⟨s.1,s.2.2,s.2.1⟩

theorem Pattern.swap (w : Pattern P Q A B X Y) : Pattern Q P B A X Y := by
  obtain ⟨l,r,m,n,o,a,b,c,d,f,g,h,k,u,v,z⟩ := w
  refine ⟨r,l,n,m,o.swap,a.swap,b.swap,c.swap,d.swap,And.symm f,And.symm g,And.symm h,
    And.symm k,u.swap,v.swap,?_⟩
  intro i hi j hj
  exact ⟨(z _ hj _ hi).1.swap,(z _ hj _ hi).2.swap⟩

def Sign (P : ι → Prop) (X U : ι → ℕ) (p : Bool) :=
  ∀ i, P i → ∀ j, P j → X i<X j → earlier p (U i) (U j)

def change (p q : Bool) := if p then q else !q

lemma earlier.neg {p : Bool} {i j : ℕ} (h : earlier p i j) : earlier (!p) j i := by
  cases p <;> exact h

lemma Sign.transfer {p q : Bool} {i j : ι} (s : Sign P X U p) (m : P i) (n : P j)
    (e : earlier q (X i) (X j)) : earlier (change p q) (U i) (U j) := by
  cases p <;> cases q
  · exact s _ n _ m e
  · exact s _ m _ n e
  · exact s _ n _ m e
  exact s _ m _ n e

lemma groupStep.up {p q : Bool} (s : groupStep X Y o a b) (l : fitsPair P Q a) (r : fitsPair P Q b)
    (x : Sign (fun i => P i ∨ Q i) X U true) (y : Sign P Y V p) (z : Sign Q Y V q) :
    groupStep U V (change p o.1,change q o.2) a b := by
  have e := s.1
  exact ⟨max_lt (lt_min (x _ (.inl l.1) _ (.inl r.1) (by omega)) (x _ (.inl l.1) _ (.inr r.2) (by omega)))
    (lt_min (x _ (.inr l.2) _ (.inl r.1) (by omega)) (x _ (.inr l.2) _ (.inr r.2) (by omega))),
    y.transfer l.1 r.1 s.2.1,z.transfer l.2 r.2 s.2.2⟩

lemma groupStep.down {p q : Bool} (s : groupStep X Y o a b) (l : fitsPair P Q a) (r : fitsPair P Q b)
    (x : Sign (fun i => P i ∨ Q i) X U false) (y : Sign P Y V p) (z : Sign Q Y V q) :
    groupStep U V (!(change p o.1),!(change q o.2)) b a := by
  have e := s.1
  exact ⟨max_lt (lt_min (x _ (.inl l.1) _ (.inl r.1) (by omega)) (x _ (.inr l.2) _ (.inl r.1) (by omega)))
    (lt_min (x _ (.inl l.1) _ (.inr r.2) (by omega)) (x _ (.inr l.2) _ (.inr r.2) (by omega))),
    (y.transfer l.1 r.1 s.2.1).neg,(z.transfer l.2 r.2 s.2.2).neg⟩

theorem Pattern.reorder {e p q : Bool} (w : Pattern P Q A B X Y)
    (x : Sign (fun i => P i ∨ Q i) X U e) (y : Sign P Y V p) (z : Sign Q Y V q) :
    Pattern P Q A B U V := by
  obtain ⟨l,r,m,n,o,a,b,c,d,f,g,h,k,u,v,t⟩ := w
  refine ⟨l,r,m,n,?_⟩
  cases e
  · refine ⟨_,d,c,b,a,k,h,g,f,v.down h k x y z,u.down f g x y z,?_⟩
    intro i hi j hj
    have ij : fitsPair P Q (i,j) := ⟨m _ hi,n _ hj⟩
    exact ⟨(t _ hi _ hj).2.down ij h x y z,(t _ hi _ hj).1.down g ij x y z⟩
  refine ⟨_,a,b,c,d,f,g,h,k,u.up f g x y z,v.up h k x y z,?_⟩
  intro i hi j hj
  have ij : fitsPair P Q (i,j) := ⟨m _ hi,n _ hj⟩
  exact ⟨(t _ hi _ hj).1.up g ij x y z,(t _ hi _ hj).2.up ij h x y z⟩

theorem middle_pattern {i j : ι} (h : Middle (fitsPair P Q) X Y (i,j))
    (hi : A i) (hj : B j) (f : ∀ u, A u → P u ∧ X u=X i ∧ Y u=Y i)
    (g : ∀ v, B v → Q v ∧ X v=X j ∧ Y v=Y j) :
    Pattern P Q A B X Y := by
  obtain ⟨_,o,a,b,c,d,l,r,m,n,x,y,z,t⟩ := h
  refine ⟨⟨_,hi⟩,⟨_,hj⟩,fun _ w => (f _ w).1,fun _ w => (g _ w).1,
    o,a,b,c,d,l,r,m,n,x,t,?_⟩
  intro u hu v hv
  obtain ⟨_,p,q⟩ := f _ hu
  obtain ⟨_,k,e⟩ := g _ hv
  simp only [groupStep,p,q,k,e]
  exact ⟨y,z⟩
end CycleLengths.Shorten
