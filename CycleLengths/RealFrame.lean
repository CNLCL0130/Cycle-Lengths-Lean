import CycleLengths.Patterns
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n r w a b c : ℕ} {P : Segment G n}
    {T S M U W D X Y Z : Row} {f g : ℕ → ℕ} {i j : Tip}

def dest (T : Row) (f : ℕ → ℕ) (i : Tip) := site T f (opposite i)

def wire (T : Row) (f : ℕ → ℕ) (X Y : Row) (i : Tip) :=
  i.1 ∈ T ∧ site T f i ∈ X ∧ dest T f i ∈ Y

def bundle (T : Row) (f : ℕ → ℕ) (S D : Row) (i : Tip) (j : Tip) :=
  j.1 ∈ S ∧ j.2=i.2 ∧ targets (lowEnd T f) (highEnd T f) (level D) j.1=
    targets (lowEnd T f) (highEnd T f) (level D) i.1

lemma bundle.self (T f D) (h : i.1 ∈ S) : bundle T f S D i i := ⟨h,rfl,rfl⟩

lemma bundle.cells (u : bundle T f S D i j) :
    level D (symb T f j)=level D (symb T f i) ∧
    level D (symb T f (opposite j))=level D (symb T f (opposite i)) := by
  obtain ⟨_,e,h⟩ := u
  simp only [targets,Prod.mk.injEq] at h
  simp only [symb,endpoint,opposite,e]
  cases i.2 <;> simp [h]

def Wired (P : Segment G n) (T : Row) (f : ℕ → ℕ) :=
  ∀ i ∈ T, G.Adj (P.v i) (P.v (f i))

lemma Wired.adj (l : Wired P T f) (h : i.1 ∈ T) :
    G.Adj (P.v (site T f i)) (P.v (dest T f i)) := by
  have t := l _ h
  rcases edge_eq.mp (site_edge T f i) with ⟨p,q⟩|⟨p,q⟩
  · rw [dest,p,q];exact t
  rw [dest,p,q];exact t.symm

def assigned (S T : Row) (f g : ℕ → ℕ) (a b : ℕ) (i : Tip) :=
  i.1 ∈ S ∧ g (symb T f i)=a ∧ g (symb T f (opposite i))=b

lemma Prepared.expand (h : Prepared n r T f M U S W D) (z : Zones (2*n) W D g)
    (l : assigned S T f g a b i) (m : bundle T f S D i j) : assigned S T f g a b j := by
  obtain ⟨u,v⟩ := m.cells
  exact ⟨m.1,(z.whole _ (h.ends (i:=j) m.1).2.1 _ (h.ends (i:=i) l.1).2.1 u).trans l.2.1,
    (z.whole _ (h.ends (i:=opposite j) m.1).2.1 _ (h.ends (i:=opposite i) l.1).2.1 v).trans l.2.2⟩

lemma Prepared.pattern (h : Prepared n r T f M U S W D) (z : Zones (2*n) W D g)
    (l : Middle (pairIn S (lowEnd T f) (highEnd T f) g a b c)
      (startCell (lowEnd T f) (highEnd T f) D) (endCell (lowEnd T f) (highEnd T f) D) (i,j)) :
    Pattern (wire T f (region n T f g a) (region n T f g b))
      (wire T f (region n T f g a) (region n T f g c)) (bundle T f S D i) (bundle T f S D j)
        (site T f) (dest T f) := by
  have toPair (v) (m : pairIn S (lowEnd T f) (highEnd T f) g a b c v) :
      fitsPair (assigned S T f g a b) (assigned S T f g a c) v := by
    obtain ⟨p,q,u,t,r,s⟩ := m
    exact ⟨⟨(mem_product.mp p).1,u,r⟩,⟨(mem_product.mp q).1,t,s⟩⟩
  have mid := l.weaken toPair
  have l' := mid.1.1
  have r' := mid.1.2
  have ends (k) (p) (e : assigned S T f g a k p) :
      wire T f (region n T f g a) (region n T f g k) p :=
    ⟨h.sub e.1,h.member z e.1 e.2.1,h.member z e.1 e.2.2⟩
  have pat := middle_pattern mid (bundle.self T f D l'.1) (bundle.self T f D r'.1)
    (fun _ m => ⟨h.expand z l' m,m.cells⟩) (fun _ m => ⟨h.expand z r' m,m.cells⟩)
  obtain ⟨p,q,m,k,o,u,v,x,y,h₁,h₂,h₃,h₄,s,t,ll⟩ := pat
  have both (a') (e : fitsPair (assigned S T f g a b) (assigned S T f g a c) a') :
      fitsPair (wire T f (region n T f g a) (region n T f g b))
        (wire T f (region n T f g a) (region n T f g c)) a' :=
    ⟨ends _ _ e.1,ends _ _ e.2⟩
  have step (e j' : Tip × Tip)
      (u' : fitsPair (assigned S T f g a b) (assigned S T f g a c) e)
      (v' : fitsPair (assigned S T f g a b) (assigned S T f g a c) j')
      (d : groupStep (startCell (lowEnd T f) (highEnd T f) D)
        (endCell (lowEnd T f) (highEnd T f) D) o e j') :
      groupStep (site T f) (dest T f) o e j' := by
    have xs : Sign (fun i => assigned S T f g a b i ∨ assigned S T f g a c i)
        (startCell (lowEnd T f) (highEnd T f) D) (site T f) true := by
      intro i' hi k' hk
      exact h.ordered (i:=i') (j:=k') (hi.elim And.left And.left) (hk.elim And.left And.left)
    have ys (t') : Sign (assigned S T f g a t')
        (endCell (lowEnd T f) (highEnd T f) D) (dest T f) true :=
      fun i' hi k' hk => h.ordered (i:=opposite i') (j:=opposite k') hi.1 hk.1
    exact d.up u' v' xs (ys b) (ys c)
  refine ⟨p,q,fun _ e => ends _ _ (m _ e),fun _ e => ends _ _ (k _ e),o,u,v,x,y,
    both _ h₁,both _ h₂,both _ h₃,both _ h₄,step _ _ h₁ h₂ s,step _ _ h₃ h₄ t,?_⟩
  intro i' hi j' hj
  have ij : fitsPair (assigned S T f g a b) (assigned S T f g a c) (i',j') :=
    ⟨m _ hi,k _ hj⟩
  exact ⟨step _ _ h₂ ij (ll _ hi _ hj).1,step _ _ ij h₃ (ll _ hi _ hj).2⟩

structure Rooms (n w : ℕ) (T : Row) (f : ℕ → ℕ) (M U X Y Z : Row) : Prop where
  x : Window n w T f M U X
  y : Window n w T f M U Y
  z : Window n w T f M U Z
  xy : Disjoint X Y
  xz : Disjoint X Z
  yz : Disjoint Y Z

theorem Prepared.rooms (h : Prepared n r T f M U S W D) (cut : Narrow (2*n) W w)
    (guard : Guard M U)
    (l : Frame S (lowEnd T f) (highEnd T f) (2*n) W D i j) :
    ∃ X Y Z, Rooms n (w+r) T f M U X Y Z ∧ Pattern (wire T f X Y) (wire T f X Z)
      (bundle T f S D i) (bundle T f S D j) (site T f) (dest T f) := by
  obtain ⟨g,a,b,c,z,e,u,v,s⟩ := l
  obtain ⟨m,k,p,_,q,t⟩ := s.1
  have hx : i.1 ∈ S := (mem_product.mp m).1
  have hy : j.1 ∈ S := (mem_product.mp k).1
  exact ⟨_,_,_,⟨h.window z cut guard (i:=i) hx p,h.window z cut guard (i:=opposite i) hx q,
    h.window z cut guard (i:=opposite j) hy t,region_dis _ _ _ _ e,region_dis _ _ _ _ u,
    region_dis _ _ _ _ v⟩,h.pattern z s⟩
end CycleLengths.Shorten
