import CycleLengths.Rectangles
import CycleLengths.Split

namespace CycleLengths.Links
open Finset SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ}

structure Tracks (G : SimpleGraph V) (a b : ℕ) where
  P : Segment G a
  Q : Segment G b
  sep : ∀ i ≤ a, ∀ j ≤ b, P.v i ≠ Q.v j

namespace Tracks
variable (C : Tracks G a b)

def Fits (S : Row) (f : ℕ → ℕ) :=
  ∀ i ∈ S, i ≤ a ∧ f i ≤ b ∧ G.Adj (C.P.v i) (C.Q.v (f i))

def Leg (x y : V) (z : ℤ) (A B : ℕ → Prop) :=
  ∃ w : G.Walk x y, w.IsPath ∧ (w.length : ℤ) = z ∧
    ∀ v ∈ w.support, (∃ i ≤ a, A i ∧ C.P.v i = v) ∨ (∃ i ≤ b, B i ∧ C.Q.v i = v)

abbrev span (i j : ℕ) := fun x => i ≤ x ∧ x ≤ j
abbrev ray (i : ℕ) := fun x => i ≤ x
abbrev void : ℕ → Prop := fun _ => False

def Turn (i j : ℕ) (z : ℤ) :=
  C.Leg (C.P.v i) (C.Q.v j) z (ray i) (ray j)

variable {C} {x y v w : V} {z z' t : ℤ} {A B D E : ℕ → Prop} {i j r s : ℕ}
  {S T : Row} {f : ℕ → ℕ}

lemma Fits.sub (h : C.Fits S f) (s : T ⊆ S) : C.Fits T f := fun _ hx => h _ (s hx)

lemma Leg.grow (h : C.Leg x y z A B) (eq : z = t) (p : ∀ i, A i → D i)
    (q : ∀ i, B i → E i) : C.Leg x y t D E := by
  obtain ⟨l,hl,e,h⟩ := h
  refine ⟨l,hl,e.trans eq,?_⟩
  intro w hw
  rcases h w hw with ⟨i,u,g,vi⟩|⟨i,u,g,vi⟩
  · exact .inl ⟨i,u,p _ g,vi⟩
  exact .inr ⟨i,u,q _ g,vi⟩

lemma Leg.flip (h : C.Leg x y z A B) : C.Leg y x z A B := by
  obtain ⟨l,hl,e,h⟩ := h
  exact ⟨l.reverse,hl.reverse,by rw [Walk.length_reverse,e],
    fun x hx => h x (by simpa using hx)⟩

lemma Leg.link (h : C.Leg x y z A B) (e : G.Adj y v) (q : C.Leg v w z' D E)
    (p1 : ∀ i, A i → D i → False) (p2 : ∀ i, B i → E i → False) :
    C.Leg x w (z+1+z') (fun i => A i ∨ D i) (fun i => B i ∨ E i) := by
  obtain ⟨l,hl,el,sl⟩ := h
  obtain ⟨m,hm,em,sm⟩ := q
  have eq : (l.append (m.cons e)).support = l.support ++ m.support := by
    rw [Walk.support_append,Walk.support_cons,List.tail_cons]
  refine ⟨l.append (m.cons e),?_,by rw [Walk.length_append,Walk.length_cons];omega,?_⟩
  · rw [Walk.isPath_def,eq,List.nodup_append]
    refine ⟨hl.support_nodup,hm.support_nodup,List.disjoint_left.mpr ?_⟩
    intro u hu hv
    rcases sl _ hu with ⟨i,hi,ai,vi⟩|⟨i,hi,ai,vi⟩ <;>
      rcases sm _ hv with ⟨j,hj,bj,vj⟩|⟨j,hj,bj,vj⟩
    · exact p1 i ai ((C.P.inj i j hi hj (vi.trans vj.symm)).symm ▸ bj)
    · exact C.sep i hi j hj (vi.trans vj.symm)
    · exact C.sep j hj i hi (vj.trans vi.symm)
    exact p2 i ai ((C.Q.inj i j hi hj (vi.trans vj.symm)).symm ▸ bj)
  intro u hu
  rw [eq,List.mem_append] at hu
  rcases hu with hu|hu
  · rcases sl u hu with ⟨i,hi,d,g⟩|⟨i,hi,d,g⟩
    · exact .inl ⟨i,hi,.inl d,g⟩
    exact .inr ⟨i,hi,.inl d,g⟩
  rcases sm u hu with ⟨i,hi,d,g⟩|⟨i,hi,d,g⟩
  · exact .inl ⟨i,hi,.inr d,g⟩
  exact .inr ⟨i,hi,.inr d,g⟩

lemma Leg.bound (h : C.Leg x y z (span i r) (span j s)) (l : i ≤ r) (u : j ≤ s) :
    0 ≤ z ∧ z ≤ (r:ℤ)-i+(s:ℤ)-j+1 := by
  classical
  obtain ⟨w,g,e,t⟩ := h
  have sub : w.support.toFinset ⊆ (Icc i r).image C.P.v ∪ (Icc j s).image C.Q.v := by
    intro v hv
    rcases t v (List.mem_toFinset.mp hv) with ⟨k,_,d,rfl⟩|⟨k,_,d,rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ (mem_Icc.mpr d))
    exact mem_union_right _ (mem_image_of_mem _ (mem_Icc.mpr d))
  have size := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    card_image_le card_image_le))
  rw [List.toFinset_card_of_nodup g.support_nodup, Walk.length_support,Nat.card_Icc,
    Nat.card_Icc] at size
  omega

variable (C)
lemma first (l : i ≤ r) (u : r ≤ a) :
    C.Leg (C.P.v i) (C.P.v r) ((r:ℤ)-i) (span i r) void := by
  obtain ⟨p,g,e,h⟩ := C.P.straight l u
  exact ⟨p,g,by omega,fun x hx => .inl (h x hx)⟩

lemma second (l : i ≤ r) (u : r ≤ b) :
    C.Leg (C.Q.v i) (C.Q.v r) ((r:ℤ)-i) void (span i r) := by
  obtain ⟨p,g,e,h⟩ := C.Q.straight l u
  exact ⟨p,g,by omega,fun x hx => .inr (h x hx)⟩

variable {C}
lemma Turns (h : C.Fits S f) (hx : i ∈ S) (p : r ≤ i) (q : s ≤ f i) :
    C.Turn r s ((i:ℤ)-r+1+(f i:ℤ)-s) := by
  obtain ⟨l,u,g⟩ := h i hx
  exact ((C.first p l).link g (C.second q u).flip (by intros;contradiction)
    (by intros;contradiction)).grow (by omega)
      (by simp only [span,void,ray,or_false];intros;omega) (by simp only [span,void,ray,false_or];intros;omega)

lemma Turn.mem (h : C.Turn 0 0 z) : ∃ k ∈ C.P.joined C.Q, (k:ℤ)=z := by
  classical
  have g : C.Leg (C.P.v 0) (C.Q.v 0) z (span 0 a) (span 0 b) := by
    obtain ⟨w,e,l,s⟩ := h
    refine ⟨w,e,l,?_⟩
    intro x hx
    rcases s x hx with ⟨i,t,d,eq⟩|⟨i,t,d,eq⟩
    · exact .inl ⟨i,t,⟨d,t⟩,eq⟩
    exact .inr ⟨i,t,⟨d,t⟩,eq⟩
  have := g.bound (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨w,e,l,s⟩ := h
  refine ⟨w.length,mem_filter.mpr ⟨mem_range.mpr (by omega),w,e,rfl,?_⟩,l⟩
  intro x hx
  rcases s x hx with ⟨i,t,_,eq⟩|⟨i,t,_,eq⟩
  · exact .inl ⟨i,t,eq⟩
  exact .inr ⟨i,t,eq⟩

lemma thin (h : C.Fits S f) : Thin S f #(C.P.joined C.Q) := by
  intro y
  refine card_le_card_of_injOn (fun x => x+1+y) ?_ ?_
  · intro x hx
    obtain ⟨g,e⟩ := mem_filter.mp hx
    obtain ⟨k,hk,v⟩ := (Turns h g (Nat.zero_le _) (Nat.zero_le _)).mem
    dsimp
    rwa [show x+1+y=k by omega]
  intro x _ z _ eq
  dsimp at eq
  omega
end Tracks
end CycleLengths.Links
