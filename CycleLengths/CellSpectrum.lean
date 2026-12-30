import CycleLengths.CellChain
namespace CycleLengths.Example
open Finset SimpleGraph
variable {n a b i j k l x y z m s r p u : ℕ} {f h : ℕ → ℕ} {R : ℕ → ℕ → Prop}
  {G : SimpleGraph (Fin (n+1))} {C : RingOrder G l}

variable {D A B : Finset ℕ}

lemma Cells.upper (v : Cells D n) :
    spectrum (graph n (cellEdge D)) ⊆ ({4,6} : Finset ℕ) ∪ ladder (n+1) #D := by
  intro l e
  have z : level D 0=0 := by simp [level]
  rcases cycle_bound v.bound v.grade z e with h|h
  · exact mem_union_left _ (by simp;omega)
  have := v.top
  exact mem_union_right _ (in_ladder (by omega) h.2.1 (by omega))

lemma Cells.small (v : Cells D n) : ({4,6} : Finset ℕ) ⊆ spectrum (graph n (cellEdge D)) := by
  have b := v.fit _ v.zero
  obtain ⟨x,y⟩ := fork_cycles (G:=graph n (cellEdge D)) (ix n)
    (fun i j _ _ => ix_inj (by omega) (by omega))
    (fun i h => adjacent (by omega) (by omega) (by omega) (.inl rfl))
    (adjacent (by omega) (by omega) (by decide) (.inr ⟨rfl,0,v.zero,by omega,by omega⟩))
    (adjacent (by omega) (by omega) (by decide) (.inr ⟨rfl,0,v.zero,by omega,by omega⟩))
  exact insert_subset (mem_spectrum.mpr x) (singleton_subset_iff.mpr (mem_spectrum.mpr y))

def picks (D : Finset ℕ) : Finset Arc := D.image (fun i => (i,1))

lemma weight_picks (D : Finset ℕ) : W (picks D)=#D := by
  have inj : Function.Injective (fun i : ℕ => (i,(1:ℕ))) := fun _ _ h => (Prod.mk.inj h).1
  rw [W,picks,sum_image inj.injOn]
  simp [wt]

lemma cell_edge_index (v : Cells D n) (h : i ∈ D) (a : x ∈ Ed (n+1) (i,1)) :
    i ≤ x ∧ x< i+3 := by
  obtain ⟨t,u,rfl⟩ := mem_image.mp a
  change t ∈ range 3 at u
  have := mem_range.mp u
  have := v.fit i h
  change i ≤ (i+t)%(n+1) ∧ (i+t)%(n+1)< i+3
  rw [Nat.mod_eq_of_lt (by omega)];omega

lemma Cells.many (v : Cells D n) (big : 15 ≤ n+1) : v.back.ring.Many (picks D) := by
  constructor
  · intro i hi j hj ne
    obtain ⟨i,a,rfl⟩ := mem_image.mp hi
    obtain ⟨j,b,rfl⟩ := mem_image.mp hj
    have p := v.sep _ a _ b (fun e => ne (congrArg (fun k => (k,1)) e))
    apply disjoint_left.mpr
    intro x h g
    have := cell_edge_index v a h
    have := cell_edge_index v b g
    omega
  intro i h
  obtain ⟨j,a,rfl⟩ := mem_image.mp h
  have := v.fit j a
  refine ⟨⟨by change j<n+1;omega,Nat.one_pos,big,?_⟩,rfl⟩
  change (graph n (cellEdge D)).Adj (ix n j) (ix n ((j+3)%(n+1)))
  rw [Nat.mod_eq_of_lt (by omega)]
  exact adjacent (by omega) (by omega) (by omega) (.inr ⟨rfl,j,a,le_rfl,by omega⟩)

lemma Cells.spectrum (v : Cells D n) (big : 15 ≤ n+1) :
    spectrum (graph n (cellEdge D))=({4,6} : Finset ℕ) ∪ ladder (n+1) #D := by
  obtain ⟨p,g⟩ := v.many big
  have l := v.back.ring.ladder_subset big (fun _ h => (g _ h).1) p
    (fun _ h => by rw [(g _ h).2];omega)
  rw [weight_picks] at l
  exact Subset.antisymm v.upper (union_subset v.small l)

lemma Cells.number (v : Cells D n) (big : 15 ≤ n+1) (gap : 2*#D+6<n+1) :
    #(CycleLengths.spectrum (graph n (cellEdge D)))=#D+3 := by
  have d : Disjoint ({4,6} : Finset ℕ) (ladder (n+1) #D) := by
    apply disjoint_left.mpr
    intro x h m
    have := ladder_range m
    simp at h;omega
  rw [v.spectrum big,card_union_of_disjoint d,ladder_card (by omega),
    show #({4,6} : Finset ℕ)=2 by decide]
  omega
end CycleLengths.Example
