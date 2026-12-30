import CycleLengths.FixedGaps
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
open scoped Pointwise
variable {V : Type*} {G : SimpleGraph V} {n a d e f g h i j x y : ℕ}
  {P : Segment G n} {p q : Bool} {r : Phase}
  {A B C D M I J K L : List ℕ} {U R S W : Row}

def UsePass (P : Segment G n) (p q : Bool) (e f g h : ℕ) (L M : List ℕ) :=
  M.Nodup ∧ M ⊆ L ∧ Pass P (middleY p q e f) (middleZ p q g h) M

def Obtainable (P : Segment G n) (p q : Bool) (e f g h : ℕ) (L : List ℕ) (y : ℕ) :=
  ∃ M, UsePass P p q e f g h L M ∧ y+M.length=L.length

def Choices (P : Segment G n) (U : Row) (L : List ℕ) (R : Row) :=
  ∀ x ∈ R, ∃ M, Reroute P M ∧ Vary U L M ∧ #(dropped n M)=x

lemma Pass.nonempty (w : Pass P i j M) : M ≠ [] := by
  obtain ⟨x,y,_,h,_⟩ := w
  exact List.ne_nil_of_length_pos h.long

lemma parts_perm (A I B J C K D : List ℕ) :
    (parts A I B J C K D).Perm (A++B++C++D++(I++J++K)) := by
  apply Multiset.coe_eq_coe.mp
  simp only [parts,← Multiset.coe_add]
  simp only [add_assoc,add_comm,add_left_comm]

lemma twist_sub (r : Phase) (p q : Bool) (A B C D : List ℕ) (sub : M ⊆ I++J++K) :
    twist r p q A B C D M ⊆ parts A I B J C K D := by
  intro x hx
  rw [(twist_perm _ _ _ _ _ _ _ _).mem_iff,List.mem_append] at hx
  rw [(parts_perm _ _ _ _ _ _ _).mem_iff,List.mem_append]
  exact hx.imp_right (fun z => sub z)

lemma install (w : Reroute P (parts A I B J C K D))
    (v : Faces (ports r a d e f g h) A B C D) (z : Fixed P p q a d e f g h)
    (m : UsePass P p q e f g h (I++J++K) M) :
    Reroute P (twist r p q A B C D M) := by
  refine ⟨twist_connect (v.outer w.strip) z m.2.2,?_,fun _ t => w.fit _ (twist_sub _ _ _ _ _ _ _ m.2.1 t)⟩
  have a := (parts_perm _ _ _ _ _ _ _).nodup_iff.mp w.simple
  obtain ⟨l,_,dis⟩ := List.nodup_append.mp a
  apply (twist_perm _ _ _ _ _ _ _ _).nodup_iff.mpr
  exact List.nodup_append.mpr ⟨l,m.1,List.disjoint_left.mpr
    (fun _ g t => List.disjoint_left.mp dis g (m.2.1 t))⟩

lemma twist_size (w : Reroute P (parts A I B J C K D))
    (v : Reroute P (twist r p q A B C D M))
    (s : y+M.length=(I++J++K).length) :
    #(dropped n (twist r p q A B C D M))=#(dropped n (parts A I B J C K D))+y := by
  have h := v.size
  have l := w.size
  rw [(twist_perm _ _ _ _ _ _ _ _).length_eq,List.length_append] at h
  rw [(parts_perm _ _ _ _ _ _ _).length_eq,List.length_append] at l
  omega

lemma Choices.realize (c : Choices P U L R) : R ⊆ P.savings := by
  intro x hx
  obtain ⟨M,h,_,rfl⟩ := c x hx
  exact h.attainable

theorem Choices.extend (c : Choices P U (parts A I B J C K D) R)
    (v : Faces (ports r a d e f g h) A B C D)
    (openGaps : Exposed U (ports r a d e f g h) I J K)
    (keep : U ⊆ W) (cover : inside W (I++J++K))
    (z : Fixed P p q a d e f g h)
    (base : UsePass P p q e f g h (I++J++K) M)
    (paths : ∀ y ∈ S, Obtainable P p q e f g h (I++J++K) y) :
    Choices P W (twist r p q A B C D M) (R+S) := by
  intro i hi
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hi
  obtain ⟨L,w,o,k⟩ := c _ hx
  obtain ⟨A',B',C',D',rfl,l,aa,bb,cc,dd⟩ := o.parts v openGaps
  obtain ⟨T,m,s⟩ := paths _ hy
  have t := install w l z m
  refine ⟨_,t,?_,by rw [twist_size w t s,k]⟩
  have eq : Vary W M T := .within base.2.2.nonempty m.2.2.nonempty
    (fun _ e => cover _ (base.2.1 e)) (fun _ e => cover _ (m.2.1 e))
  exact (aa.enlarge keep).twist (bb.enlarge keep) (cc.enlarge keep) (dd.enlarge keep) eq r p q
end CycleLengths.Shorten
