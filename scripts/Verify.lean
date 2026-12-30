import CycleLengths

/- Direct type checks with the paper's cycle predicate expanded to mathlib walks.
These checks depend on the results of the project and add no assumptions. -/
open SimpleGraph Finset
open scoped Classical
universe u

#check (show
  ∃ D : ℕ, 0 < D ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsHamiltonian → 3 ≤ G.minDegree →
    Fintype.card V ≤ D * #((range (Fintype.card V+1)).filter fun k =>
      ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length=k) from by
  obtain ⟨D,h,w⟩ := CycleLengths.theorem1.{u}
  refine ⟨D,h,?_⟩
  intro V _ _ G _ ham deg
  apply (w V G ham deg).trans
  apply le_of_eq
  congr 2
  ext k
  simp only [CycleLengths.spectrum, CycleLengths.HasLength, mem_filter])

#check (show
  ∃ D : ℕ, 0 < D ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsHamiltonian → 3 ≤ G.minDegree →
    ∀ x y, G.Adj x y → Fintype.card V ≤ D *
      #(((range (Fintype.card V+1)).filter fun k =>
        ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.length=k).filter fun k =>
        ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.length=k ∧ s(x,y) ∈ p.edges) from by
  obtain ⟨D,h,w⟩ := CycleLengths.prescribed.{u}
  refine ⟨D,h,?_⟩
  intro V _ _ G _ ham deg x y e
  apply (w V G ham deg x y e).trans
  apply le_of_eq
  congr 2
  ext k
  simp only [CycleLengths.through, CycleLengths.spectrum, CycleLengths.HasLength, mem_filter])

#check (show
  ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsHamiltonian → 3 ≤ G.minDegree →
    (Fintype.card V+5)/6+3 ≤ #((range (Fintype.card V+1)).filter fun k =>
      ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length=k) from by
  obtain ⟨N,w⟩ := CycleLengths.theorem2.{u}
  refine ⟨N,?_⟩
  intro V _ _ G _ big ham deg
  apply (w V G big ham deg).trans
  apply le_of_eq
  congr 1
  ext k
  simp only [CycleLengths.spectrum, CycleLengths.HasLength, mem_filter])

#print axioms CycleLengths.theorem1
#print axioms CycleLengths.prescribed
#print axioms CycleLengths.theorem2
