import CycleLengths.TwoIntervals

namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ}

structure Connector (C : Tracks G a b) where
  n : ℕ
  gap : a+b+2 ≤ n

namespace Connector
variable {C : Tracks G a b} (M : Connector C)

def real (x : ℕ) := x ≤ a ∨ M.n-b ≤ x ∧ x ≤ M.n
def val (x : ℕ) := if x ≤ a then C.P.v x else C.Q.v (M.n-x)

def graph : SimpleGraph ℕ where
  Adj x y := (M.real x ∧ M.real y ∧ G.Adj (M.val x) (M.val y)) ∨
    (a ≤ x ∧ x ≤ M.n-b ∧ a ≤ y ∧ y ≤ M.n-b ∧ (x+1=y ∨ y+1=x))
  symm := by
    intro i j e
    rcases e with ⟨p,q,u⟩|⟨p,q,r,s,t⟩
    · exact .inl ⟨q,p,u.symm⟩
    exact .inr ⟨r,s,p,q,t.symm⟩
  loopless := by
    intro i e
    rcases e with ⟨_,_,g⟩|⟨_,_,_,_,t⟩
    · exact g.ne rfl
    omega

lemma valP {i : ℕ} (h : i ≤ a) : M.val i = C.P.v i := if_pos h
lemma valQ {j : ℕ} (h : j ≤ b) : M.val (M.n-j) = C.Q.v j := by
  have := M.gap
  rw [val,if_neg (by omega),Nat.sub_sub_self (by omega)]

lemma edgeP {x y : ℕ} (p : x ≤ a) (q : y ≤ a) (g : G.Adj (C.P.v x) (C.P.v y)) :
    M.graph.Adj x y :=
  .inl ⟨.inl p,.inl q,by rw [M.valP p,M.valP q];exact g⟩

lemma edgeQ {x y : ℕ} (p : x ≤ b) (q : y ≤ b) (g : G.Adj (C.Q.v x) (C.Q.v y)) :
    M.graph.Adj (M.n-x) (M.n-y) :=
  .inl ⟨.inr ⟨by omega,by omega⟩,.inr ⟨by omega,by omega⟩,by rw [M.valQ p,M.valQ q];exact g⟩

lemma edgeL {x y : ℕ} (p : x ≤ a) (q : y ≤ b) (g : G.Adj (C.P.v x) (C.Q.v y)) :
    M.graph.Adj x (M.n-y) :=
  .inl ⟨.inl p,.inr ⟨by omega,by omega⟩,by rw [M.valP p,M.valQ q];exact g⟩

def path : Segment M.graph M.n where
  v := id
  inj := fun _ _ _ _ h => h
  edge := by
    intro i hi
    change M.graph.Adj i (i+1)
    have := M.gap
    by_cases e : i<a
    · exact M.edgeP e.le e (C.P.edge i e)
    by_cases f : i<M.n-b
    · exact .inr ⟨by omega,by omega,by omega,by omega,.inl rfl⟩
    have g := M.edgeQ (show M.n-(i+1) ≤ b by omega) (show M.n-(i+1)+1 ≤ b by omega)
      (C.Q.edge _ (by omega))
    rw [show M.n-(M.n-(i+1))=i+1 by omega,show M.n-(M.n-(i+1)+1)=i by omega] at g
    exact g.symm

lemma covered_le : C.covered ≤ #M.path.vertices := by
  classical
  let P := C.P.vertices ∪ C.P.heads C.Q
  let Q := C.Q.vertices ∪ C.Q.heads C.P
  have p (i) (hi : i ∈ P) : i ≤ a ∧ i ∈ M.path.vertices := by
    have := M.gap
    rcases mem_union.mp hi with t|t
    · obtain ⟨l,j,r,d,e⟩ := C.P.vertex_iff.mp t
      exact ⟨l,M.path.vertex_iff.mpr ⟨by omega,j,by omega,d,M.edgeP l r e⟩⟩
    obtain ⟨u,j,r,e⟩ := mem_filter.mp t
    have l := Nat.le_of_lt_succ (mem_range.mp u)
    exact ⟨l,M.path.vertex_iff.mpr ⟨by omega,M.n-j,by omega,by omega,M.edgeL l r e⟩⟩
  have q (i) (hi : i ∈ Q) : i ≤ b ∧ M.n-i ∈ M.path.vertices := by
    have := M.gap
    rcases mem_union.mp hi with t|t
    · obtain ⟨l,j,r,d,e⟩ := C.Q.vertex_iff.mp t
      exact ⟨l,M.path.vertex_iff.mpr ⟨by omega,M.n-j,by omega,by omega,M.edgeQ l r e⟩⟩
    obtain ⟨u,j,r,e⟩ := mem_filter.mp t
    have l := Nat.le_of_lt_succ (mem_range.mp u)
    exact ⟨l,M.path.vertex_iff.mpr ⟨by omega,j,by omega,by omega,(M.edgeL r l e.symm).symm⟩⟩
  let U := Q.image (fun i => M.n-i)
  have := M.gap
  have dis : Disjoint P U := by
    apply disjoint_left.mpr
    intro i hi hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    have := (p _ hi).1
    have := (q _ hj).1
    omega
  have c : #U = #Q := by
    apply card_image_of_injOn
    intro i hi j hj e
    have := (q _ hi).1
    have := (q _ hj).1
    dsimp at e
    omega
  have sub : P ∪ U ⊆ M.path.vertices := by
    apply union_subset (fun _ hx => (p _ hx).2)
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (q _ hj).2
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,c] at le
  exact le
end Connector
end CycleLengths.Links.Tracks
