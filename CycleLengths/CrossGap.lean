import CycleLengths.Connector

namespace CycleLengths.Links.Tracks.Connector
open Finset SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {C : Tracks G a b}
    {M : Connector C} {x y e : ℕ}

lemma forced (p : M.graph.Walk x y) (hp : p.IsPath) (hy : M.real y)
    (l : a ≤ x) (u : x ≤ M.n-b)
    (towards : (e=M.n-b ∧ a<x ∧ x-1 ∉ p.support) ∨
      (e=a ∧ x<M.n-b ∧ x+1 ∉ p.support)) :
    ∃ q : M.graph.Walk e y, q.IsPath ∧ q.support ⊆ p.support ∧
      p.length = q.length+(x-e)+(e-x) := by
  induction p with
  | @nil i =>
    have he : e = i := by unfold real at hy;omega
    subst e
    exact ⟨.nil,hp,fun _ h => h,by omega⟩
  | @cons i j k edge w ih =>
    by_cases bnd : e=i
    · subst e
      exact ⟨_,hp,fun _ h => h,by omega⟩
    obtain ⟨hw,out⟩ := (Walk.cons_isPath_iff _ _).mp hp
    have inside : ¬ M.real i := by unfold real;omega
    obtain ⟨_,_,l',u',step⟩ := edge.resolve_left (fun h => inside h.1)
    have jm : j ∈ (w.cons edge).support := by
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ w.start_mem_support
    have dir : (e=M.n-b ∧ i+1=j) ∨ (e=a ∧ j+1=i) := by
      rcases towards with ⟨t,v,d⟩|⟨t,v,d⟩
      · have ne : i-1≠j := fun h => d (h.symm ▸ jm)
        omega
      have ne : i+1≠j := fun h => d (h.symm ▸ jm)
      omega
    have next : (e=M.n-b ∧ a<j ∧ j-1 ∉ w.support) ∨ (e=a ∧ j<M.n-b ∧ j+1 ∉ w.support) := by
      rcases dir with ⟨r,t⟩|⟨r,t⟩
      · exact .inl ⟨r,by omega,by rwa [show j-1=i by omega]⟩
      exact .inr ⟨r,by omega,by rwa [t]⟩
    obtain ⟨q,hq,sub,d⟩ := ih hw hy l' u' next
    refine ⟨q,hq,?_,?_⟩
    · intro z hz
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ (sub hz)
    rw [Walk.length_cons]
    omega

lemma leave {i : ℕ} (hi : M.real i) (edge : M.graph.Adj i x) (bad : ¬ M.real x)
    (p : M.graph.Walk x y) (hp : p.IsPath) (out : i ∉ p.support) (hy : M.real y) :
    ∃ j, ((i=a ∧ j=M.n-b) ∨ (i=M.n-b ∧ j=a)) ∧
    ∃ q : M.graph.Walk j y, q.IsPath ∧ q.support ⊆ p.support ∧
      p.length+1 = q.length+(M.n-b-a) := by
  obtain ⟨li,ui,l,u,g⟩ := edge.resolve_left (fun z => bad z.2.1)
  unfold real at hi bad
  rcases g with g|g
  · obtain ⟨q,w,s,d⟩ := forced (e:=M.n-b) p hp hy l u
      (.inl ⟨rfl,by omega,by rwa [show x-1=i by omega]⟩)
    exact ⟨M.n-b,.inl ⟨by omega,rfl⟩,q,w,s,by omega⟩
  obtain ⟨q,w,s,d⟩ := forced (e:=a) p hp hy l u (.inr ⟨rfl,by omega,by rwa [g]⟩)
  exact ⟨a,.inr ⟨by omega,rfl⟩,q,w,s,by omega⟩
end CycleLengths.Links.Tracks.Connector
