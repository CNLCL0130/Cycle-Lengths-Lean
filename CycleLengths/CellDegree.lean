import CycleLengths.CellSpectrum
namespace CycleLengths.Example
open Finset SimpleGraph
variable {n a b i j k l x y z m s r p u : ℕ} {f h : ℕ → ℕ} {R : ℕ → ℕ → Prop}
  {G : SimpleGraph (Fin (n+1))} {C : RingOrder G l}

variable {D A B : Finset ℕ}

lemma ix_self (u : Fin (n+1)) : ix n u.val=u := Fin.ext (Nat.mod_eq_of_lt u.isLt)

lemma degree_three [DecidableRel G.Adj] (x y z : Fin (n+1)) (u : Fin (n+1))
    (a : G.Adj u x) (b : G.Adj u y) (c : G.Adj u z) (e : x ≠ y) (f : x ≠ z) (g : y ≠ z) :
    3 ≤ G.degree u := by
  have s : ({x,y,z} : Finset _) ⊆ G.neighborFinset u := by
    simp [insert_subset_iff,G.mem_neighborFinset,a,b,c]
  have v := card_le_card s
  simp [e,f,g,card_neighborFinset_eq_degree] at v
  exact v

lemma Backbone.degree [DecidableRel (graph n R).Adj] (v : Backbone n R)
    (jumps : ∀ i ≤ n, ∃ j ≤ n, (i+1<j ∧ j+1<n+1+i ∨ j+1< i ∧ i+1<n+1+j) ∧ link R i j) :
    3 ≤ (graph n R).minDegree := by
  apply SimpleGraph.le_minDegree_of_forall_le_degree
  intro u
  obtain ⟨i,hi,rfl⟩ : ∃ i ≤ n, ix n i=u := ⟨u.val,Nat.le_of_lt_succ u.isLt,ix_self _⟩
  obtain ⟨j,hj,d,e⟩ := jumps i hi
  have a : (graph n R).Adj (ix n i) (ix n j) :=
    ⟨fun h => by have := ix_inj hi hj h;omega,.inl (by rwa [ix_val hi,ix_val hj])⟩
  have := v.pos
  have wrap : (graph n R).Adj (ix n n) (ix n 0) :=
    ⟨fun e => by have := ix_inj le_rfl (Nat.zero_le _) e;omega,
      .inr (.inr ⟨ix_val (Nat.zero_le _),ix_val le_rfl⟩)⟩
  have distinct {x y} (hx : x ≤ n) (hy : y ≤ n) (ne : x ≠ y) :
      ix n x ≠ ix n y := fun h => ne (ix_inj hx hy h)
  have step (x) (h : x<n) : (graph n R).Adj (ix n x) (ix n (x+1)) :=
    adjacent h.le h (by omega) (v.step x h)
  by_cases b : i=0
  · subst i
    apply degree_three _ _ _ _ wrap.symm (step 0 (by omega)) a <;> apply distinct <;> omega
  have l := (step (i-1) (by omega)).symm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at l
  rcases hi.eq_or_lt with rfl|h
  · apply degree_three _ _ _ _ l wrap a <;> apply distinct <;> omega
  apply degree_three _ _ _ _ l (step _ h) a <;> apply distinct <;> omega

lemma Cells.degree [DecidableRel (graph n (cellEdge D)).Adj] (v : Cells D n) :
    3 ≤ (graph n (cellEdge D)).minDegree := by
  apply v.back.degree
  intro i hi
  obtain ⟨x,h,a,b⟩ := v.full i hi
  have := v.fit _ h
  by_cases c : i ≤ x+2
  · exact ⟨i+3,by omega,by omega,.inl (.inr ⟨rfl,x,h,a,c⟩)⟩
  exact ⟨i-3,by omega,by omega,.inr (.inr ⟨by omega,x,h,by omega,by omega⟩)⟩
end CycleLengths.Example
