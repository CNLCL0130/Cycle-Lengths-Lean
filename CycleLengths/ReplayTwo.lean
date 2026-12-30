import CycleLengths.Replay
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}


structure TwoFaces (A B C : List ℕ) (a b c d : ℕ) : Prop where
  l : A.getLast?=some a
  x : B.head?=some b
  y : B.getLast?=some c
  r : C.head?=some d

lemma TwoFaces.perm (A I B J C : List ℕ) :
    (A++I++B++J++C).Perm (A++B.reverse++C++(I++J)) := by
  apply Multiset.coe_eq_coe.mp
  simp only [← Multiset.coe_add,Multiset.coe_reverse,add_assoc,add_comm,add_left_comm]

lemma TwoFaces.apply (t : TwoFaces A B C a b c d)
    (w : Reroute (basePath n E) (A++I++B++J++C))
    (ac : (chordGraph E).Adj a c) (bd : (chordGraph E).Adj b d) :
    Reroute (basePath n E) (A++B.reverse++C) := by
  have l := w.strip.first
  have u := w.strip.last
  have g := w.strip.links
  simp only [List.chain'_append] at g
  have ax : A.head?=some 0 := by
    obtain ⟨T,rfl⟩ := List.getLast?_eq_some_iff.mp t.l
    cases T <;> simpa using l
  have cx : C.getLast?=some n := by
    obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp t.r
    cases T <;> simpa [List.getLast?_append] using u
  have p : Strip (basePath n E) 0 a A := ⟨ax,t.l,g.1.1.1.1⟩
  have q : Strip (basePath n E) b c B := ⟨t.x,t.y,g.1.1.2.1⟩
  have r : Strip (basePath n E) d n C := ⟨t.r,cx,g.2.1⟩
  exact Arrangement.Reroute.permuted w (perm _ _ _ _ _) ((p.connect ac q.rev).connect bd r)

lemma TwoFaces.vary (t : TwoFaces A B C a b c d)
    (v : Vary U (A++I++B++J++C) L) (x : outside U (a::I++[b]))
    (y : outside U (c::J++[d])) :
    ∃ A' B' C', L=A'++I++B'++J++C' ∧ TwoFaces A' B' C' a b c d ∧
      Vary U (A++B.reverse++C) (A'++B'.reverse++C') := by
  have z : Vary U (A++I++(B++J++C)) L := by simpa using v
  have p : (B++J++C).head?=some b := by simp [List.head?_append,t.x]
  obtain ⟨A',T,rfl,k,l,u,g⟩ := z.gap t.l p x
  obtain ⟨B',C',rfl,e,f,h,j⟩ := l.gap t.y t.r y
  have i : B'.head?=some b := by
    obtain ⟨T,rfl⟩ := List.getLast?_eq_some_iff.mp h
    cases T <;> simpa using g
  exact ⟨_,_,_,by simp,⟨u,i,h,j⟩,(k.join e.rev).join f⟩

lemma perm_remain (nodup : L.Nodup) (v : L.Perm (N++I)) :
    N.toFinset=L.toFinset \ I.toFinset := by
  have d := (List.nodup_append.mp (v.nodup_iff.mp nodup)).2.2
  ext i
  simp only [mem_sdiff,List.mem_toFinset,v.mem_iff,List.mem_append]
  exact ⟨fun h => ⟨.inl h,List.disjoint_left.mp d h⟩,fun h => h.1.resolve_right h.2⟩

lemma TwoFaces.replay (t : TwoFaces A B C a b c d)
    (nodup : (A++I++B++J++C).Nodup) (x : outside U (a::I++[b]))
    (y : outside U (c::J++[d])) (ac : a ≠ c) (bd : b ≠ d) :
    Replay (A++I++B++J++C) (A++B.reverse++C) U (I++J).toFinset {edge a c,edge b d} := by
  refine ⟨perm_remain nodup (perm _ _ _ _ _),?_,?_⟩
  · intro n E l w
    exact t.apply w ⟨ac,.inr (l (by simp))⟩ ⟨bd,.inr (l (by simp))⟩
  intro n E L l _ v w
  obtain ⟨A',B',C',rfl,r,p⟩ := t.vary v x y
  exact ⟨_,r.apply w ⟨ac,.inr (l (by simp))⟩ ⟨bd,.inr (l (by simp))⟩,p,
    by simp only [List.length_append,List.length_reverse];omega⟩
end CycleLengths.Shorten
