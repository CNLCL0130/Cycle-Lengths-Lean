import CycleLengths.CrossGap
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {C : Tracks G a b}

lemma Twin.prepend {x y z u v : V} {A B I J : ℕ → Prop} {k : ℤ}
    (h : C.Twin y z u v k I J) (g : C.Leg x x 0 A B) (e : G.Adj x y)
    (d : ∀ i, A i → I i → False) (f : ∀ i, B i → J i → False) :
    C.Twin x z u v (k+1) (fun i => A i ∨ I i) (fun i => B i ∨ J i) := by
  obtain ⟨l,t,R,S,T,U,eq,p,q,dis,dis',a,b⟩ := h
  have w := g.link e p (fun i hi r => d i hi (a i (.inl r))) (fun i hi s => f i hi (b i (.inl s)))
  refine ⟨0+1+l,t,_,_,_,_,by omega,w,q,?_,?_,?_,?_⟩
  · rintro i (x|x) y
    · exact d i x (a i (.inr y))
    exact dis _ x y
  · rintro i (x|x) y
    · exact f i x (b i (.inr y))
    exact dis' _ x y
  · rintro i ((x|x)|x)
    · exact .inl x
    · exact .inr (a _ (.inl x))
    exact .inr (a _ (.inr x))
  rintro i ((x|x)|x)
  · exact .inl x
  · exact .inr (b _ (.inl x))
  exact .inr (b _ (.inr x))

namespace Connector
variable {M : Connector C} {x y : ℕ}
lemma alone (hx : M.real x) :
    C.Leg (M.val x) (M.val x) 0 (fun i => i=x) (fun j => M.n-j=x) := by
  refine ⟨.nil,Walk.IsPath.nil,by simp,?_⟩
  intro v hv
  simp at hv
  subst v
  rcases hx with h|⟨l,r⟩
  · exact .inl ⟨x,h,rfl,(M.valP h).symm⟩
  have := M.gap
  exact .inr ⟨M.n-x,by omega,by omega,by rw [val,if_neg (by omega)]⟩

def Projects (M : Connector C) (p : M.graph.Walk x y) :=
  C.Leg (M.val x) (M.val y) p.length (fun i => i ∈ p.support) (fun j => M.n-j ∈ p.support) ∨
    (a ∈ p.support ∧ M.n-b ∈ p.support ∧ ∃ i j, ((i=a ∧ j=M.n-b) ∨ (i=M.n-b ∧ j=a)) ∧
      C.Twin (M.val x) (M.val y) (M.val i) (M.val j) ((p.length:ℤ)-(M.n-b-a:ℕ))
        (fun i => i ∈ p.support) (fun j => M.n-j ∈ p.support))

lemma real_step {v : ℕ} (hx : M.real x) (e : M.graph.Adj x v) (hv : M.real v)
    (p : M.graph.Walk v y) (out : x ∉ p.support) (h : M.Projects p) :
    M.Projects (p.cons e) := by
  have edge : G.Adj (M.val x) (M.val v) := by
    rcases e with g|g
    · exact g.2.2
    have := M.gap
    unfold real at hx hv
    omega
  have d : ∀ i, i=x → i ∈ p.support → False := fun i hi g => out (hi ▸ g)
  have f : ∀ i, M.n-i=x → M.n-i ∈ p.support → False := fun _ hi g => out (hi ▸ g)
  rcases h with h|⟨l,r,i,j,t,w⟩
  · left
    simp only [Walk.support_cons,List.mem_cons]
    exact ((alone hx).link edge h d f).grow (by rw [Walk.length_cons];omega)
      (fun _ g => g) (fun _ g => g)
  right
  simp only [Walk.support_cons,List.mem_cons,Walk.length_cons,Nat.cast_add,Nat.cast_one]
  refine ⟨.inr l,.inr r,i,j,t,?_⟩
  convert w.prepend (alone hx) edge d f using 1
  omega

lemma across {v j : ℕ} (e : M.graph.Adj x v) (hx : M.real x) (p : M.graph.Walk v y)
    (out : x ∉ p.support) (mode : (x=a ∧ j=M.n-b) ∨ (x=M.n-b ∧ j=a))
    (q : M.graph.Walk j y) (sub : q.support ⊆ p.support) (eq : p.length+1=q.length+(M.n-b-a))
    (pr : M.Projects q) : M.Projects (p.cons e) := by
  have jm := sub q.start_mem_support
  rcases pr with h|⟨l,r,_⟩
  · right
    rw [Walk.support_cons]
    have ends : a ∈ x :: p.support ∧ M.n-b ∈ x :: p.support := by
      rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [jm]
    refine ⟨ends.1,ends.2,x,j,mode,0,q.length,_,_,_,_,by rw [Walk.length_cons];omega,
      alone hx,h.flip,?_,?_,?_,?_⟩
    · intro i hi g
      exact out (hi ▸ sub g)
    · intro i hi g
      exact out (hi ▸ sub g)
    · intro i m
      exact List.mem_cons.mpr (m.imp_right (fun k => sub k))
    intro i m
    exact List.mem_cons.mpr (m.imp_right (fun k => sub k))
  exfalso
  rcases mode with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact out (sub l)
  exact out (sub r)

lemma project (p : M.graph.Walk x y) (hx : M.real x) (hy : M.real y) (hp : p.IsPath) :
    M.Projects p := by
  have aux (n : ℕ) (x : ℕ) (p : M.graph.Walk x y) (hx : M.real x) (hp : p.IsPath)
      (eq : p.length = n) : M.Projects p := by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      cases p with
      | nil =>
        left
        simpa using alone hx
      | @cons x v y e w =>
        rw [Walk.length_cons] at eq
        obtain ⟨hw,out⟩ := (Walk.cons_isPath_iff _ _).mp hp
        by_cases hv : M.real v
        · exact real_step hx e hv w out (ih w.length (by omega) _ w hv hw rfl)
        obtain ⟨j,g,q,hq,sub,u⟩ := leave hx e hv w hw out hy
        have hj : M.real j := by unfold real;omega
        exact across e hx w out g q sub u (ih q.length (by have := M.gap;omega) _ q hj hq rfl)
  exact aux _ _ p hx hp rfl
end Connector
end CycleLengths.Links.Tracks
