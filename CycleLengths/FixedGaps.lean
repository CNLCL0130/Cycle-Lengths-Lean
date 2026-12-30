import CycleLengths.Rotations
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {P : Segment G n}
  {x y : ℕ} {A B C D L R I J K : List ℕ} {l : Ports} {U : Row}

lemma Vary.gap (v : Vary U (A++I++B) L) (a : A.getLast?=some x)
    (b : B.head?=some y) (live : outside U (x::I++[y])) :
    ∃ A' B', L=A'++I++B' ∧ Vary U A A' ∧ Vary U B B' ∧
      A'.getLast?=some x ∧ B'.head?=some y := by
  obtain ⟨T,rfl⟩ := List.getLast?_eq_some_iff.mp a
  obtain ⟨S,rfl⟩ := List.head?_eq_some_iff.mp b
  have w : Vary U (T++(x::I++[y])++S) L := by simpa using v
  obtain ⟨C,D,g,u,p⟩ := w.extract (by simp) live
  refine ⟨C++[x],y::D,by simpa using g,u.join (.same _),?_,by simp,by simp⟩
  exact (Vary.same [y]).join p

structure Faces (l : Ports) (A B C D : List ℕ) : Prop where
  a : A.getLast?=some l.a
  d : B.head?=some l.d
  e : B.getLast?=some l.e
  f : C.head?=some l.f
  g : C.getLast?=some l.g
  h : D.head?=some l.h

def Exposed (U : Row) (l : Ports) (I J K : List ℕ) :=
  outside U (l.a::I++[l.d]) ∧ outside U (l.e::J++[l.f]) ∧ outside U (l.g::K++[l.h])

def parts (A I B J C K D : List ℕ) := A++I++B++J++C++K++D

lemma Exterior.faces (e : Exterior P l A B C D) : Faces l A B C D :=
  ⟨e.pre.last,e.one.first,e.one.last,e.two.first,e.two.last,e.post.first⟩

lemma Faces.outer (w : Faces l A B C D) (p : Strip P 0 n (parts A I B J C K D)) :
    Exterior P l A B C D := by
  have a := p.first
  have d := p.last
  simp only [parts,List.head?_append,List.getLast?_append] at a d
  have h : A.head?.isSome := by
    rw [List.isSome_head?];exact List.getLast?_eq_some_iff.mp w.a |>.elim fun _ e => by simp [e]
  have v : D.getLast?.isSome := by
    rw [List.getLast?_isSome];exact List.head?_eq_some_iff.mp w.h |>.elim fun _ e => by simp [e]
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp v
  simp only [hx,hy,Option.some_or] at a d
  have z := p.links
  simp only [parts,List.chain'_append] at z
  exact ⟨⟨by simpa [hx] using a,w.a,z.1.1.1.1.1.1⟩,⟨w.d,w.e,z.1.1.1.1.2.1⟩,
    ⟨w.f,w.g,z.1.1.2.1⟩,⟨w.h,by simpa [hy] using d,z.2.1⟩⟩

theorem Vary.parts (p : Vary U (parts A I B J C K D) L)
    (w : Faces l A B C D) (u : Exposed U l I J K) :
    ∃ A' B' C' D', L=parts A' I B' J C' K D' ∧ Faces l A' B' C' D' ∧
      Vary U A A' ∧ Vary U B B' ∧ Vary U C C' ∧ Vary U D D' := by
  have a : Vary U (A++I++(B++J++C++K++D)) L := by simpa [Shorten.parts] using p
  have b : (B++J++C++K++D).head?=some l.d := by simp [List.head?_append,w.d]
  obtain ⟨A',T,rfl,aa,bb,x,y⟩ := a.gap w.a b u.1
  have c : (C++K++D).head?=some l.f := by simp [List.head?_append,w.f]
  have e : Vary U (B++J++(C++K++D)) T := by simpa using bb
  obtain ⟨B',W,rfl,q,r,t,v⟩ := e.gap w.e c u.2.1
  obtain ⟨C',D',rfl,f,g,j,k⟩ := r.gap w.g w.h u.2.2
  have l₁ := List.getLast?_eq_some_iff.mp t
  have l₂ := List.getLast?_eq_some_iff.mp j
  obtain ⟨R₁,z₁⟩ := l₁
  obtain ⟨R₂,z₂⟩ := l₂
  have bd : B'.head?=some l.d := by
    rw [z₁] at y ⊢
    cases R₁ <;> simpa using y
  have cf : C'.head?=some l.f := by
    rw [z₂] at v ⊢
    cases R₂ <;> simpa using v
  exact ⟨A',B',C',D',by simp [Shorten.parts],⟨x,bd,t,cf,j,k⟩,aa,q,f,g⟩
end CycleLengths.Shorten
