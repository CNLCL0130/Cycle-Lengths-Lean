import CycleLengths.PlainEstimates
namespace CycleLengths
universe u

/-- Uniform stability for every Hamiltonian ordering. -/
theorem lemma4_1 : Stability.{u} :=
  stability_of_estimates Cutting.marked_estimates Cutting.plain_estimates

/-- Main sharp lower bound for all sufficiently large orders. -/
theorem theorem2 : Theorem2.{u} := theorem2_of_stability lemma4_1

theorem both_theorems : Theorem1.{u} ∧ Theorem2.{u} :=
  ⟨theorem1,theorem2⟩
end CycleLengths
