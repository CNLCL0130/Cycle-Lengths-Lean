import CycleLengths.BridgeEdges
namespace CycleLengths.Example
open Finset SimpleGraph
variable {n a b i j k l x y z m s r p u : ℕ} {f h : ℕ → ℕ} {R : ℕ → ℕ → Prop}
  {G : SimpleGraph (Fin (n+1))} {C : RingOrder G l}

/-- The order and actual edge count give average degree at least three.
All cycles are in the two asserted windows. -/
theorem subdivision (r : ℕ) (u : 6 ≤ r) :
    ∃ G : SimpleGraph (Fin (2*r+r^2)), G.IsHamiltonian ∧ Nat.card G.edgeSet=2*r^2 ∧
      3*(2*r+r^2) ≤ 2*Nat.card G.edgeSet ∧
      (∀ l ∈ spectrum G, l ≤ 2*r ∨ r^2+4 ≤ l ∧ l ≤ r^2+2*r) ∧
      r-2 ≤ #(spectrum G) ∧ #(spectrum G) ≤ 4*r := by
  suffices ∀ N : ℕ, N=2*r+r^2 →
      ∃ G : SimpleGraph (Fin N), G.IsHamiltonian ∧ Nat.card G.edgeSet=2*r^2 ∧
        3*N ≤ 2*Nat.card G.edgeSet ∧
        (∀ l ∈ spectrum G, l ≤ 2*r ∨ r^2+4 ≤ l ∧ l ≤ r^2+2*r) ∧
        r-2 ≤ #(spectrum G) ∧ #(spectrum G) ≤ 4*r from this _ rfl
  intro N size
  cases N with
  | zero => omega
  | succ n =>
    have h : Backbone n (bridge r) := ⟨by omega,fun _ _ => .inl rfl⟩
    exact ⟨_,h.hamilton,bridge_size u size,by
      rw [bridge_size u size];nlinarith [Nat.mul_le_mul_right r u],
      fun _ => stretch_range u size,short_internal u size,stretch_count u size⟩

theorem average_example (r : ℕ) (u : 6 ≤ r) :
    ∃ N : ℕ, r^2 ≤ N ∧ ∃ G : SimpleGraph (Fin N), G.IsHamiltonian ∧
      3*N ≤ 2*Nat.card G.edgeSet ∧ #(spectrum G) ≤ 4*N.sqrt ∧ N.sqrt ≤ 2*#(spectrum G) := by
  obtain ⟨G,h,_,e,_,a,b⟩ := subdivision r u
  have l : r ≤ (2*r+r^2).sqrt := Nat.le_sqrt'.mpr (by omega)
  have x : (2*r+r^2).sqrt < r+1 := by
    by_contra! m
    have := Nat.le_sqrt'.mp m
    nlinarith
  exact ⟨_,by omega,G,h,e,by omega,by omega⟩
end CycleLengths.Example
