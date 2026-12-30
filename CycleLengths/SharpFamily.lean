import CycleLengths.CellStarts
namespace CycleLengths.Example
open Finset SimpleGraph
variable {n a b i j k l x y z m s r p u : ℕ} {f h : ℕ → ℕ} {R : ℕ → ℕ → Prop}
  {G : SimpleGraph (Fin (n+1))} {C : RingOrder G l}

variable {D A B : Finset ℕ}

lemma cut_after_gap (sub : A ⊆ range s) (few : #A<s) :
    ∃ p<s, A.image (shift s p) ⊆ range (s-1) ∧ #(A.image (shift s p))=#A := by
  have g : ¬ range s ⊆ A := by
    intro b
    have := card_le_card b;rw [card_range] at this;omega
  obtain ⟨x,h,u⟩ := not_subset.mp g
  have l := mem_range.mp h
  let p := if x+1=s then 0 else x+1
  have a : p<s := by unfold p;split <;> omega
  have e : rot s p (s-1)=x := by
    unfold rot p;split
    · rw [Nat.mod_eq_of_lt (by omega)];omega
    rw [show x+1+(s-1)=x+s by omega,Nat.add_mod_right,Nat.mod_eq_of_lt l]
  refine ⟨p,a,?_,?_⟩
  · intro i m
    obtain ⟨y,b,rfl⟩ := mem_image.mp m
    have w : shift s p y < s := Nat.mod_lt _ (by omega)
    by_contra v
    have z := shift_undo a (mem_range.mp (sub b))
    rw [mem_range] at v
    rw [show shift s p y=s-1 by omega,e] at z
    exact u (z ▸ b)
  apply card_image_of_injOn
  intro i hi j hj b
  exact (shift_undo a (mem_range.mp (sub hi))).symm.trans
    ((congrArg (rot s p) b).trans (shift_undo a (mem_range.mp (sub hj))))

def Exact (G : SimpleGraph (Fin (n+1))) (s : ℕ) : Prop :=
  G.IsHamiltonian ∧ (∀ [DecidableRel G.Adj], 3 ≤ G.minDegree) ∧
    spectrum G=({4,6} : Finset ℕ) ∪ ladder (n+1) s ∧ #(spectrum G)=s+3

/-- Arbitrary choices of at most five contracted links. Cyclically
renumbering the blocks puts an uncontracted link at the cut. -/
theorem any_contractions (hs : 6 ≤ s) (sub : A ⊆ range s) (small : #A ≤ 5)
    (size : n+1+#A=6*s) :
    ∃ p<s, let B := A.image (shift s p)
           B ⊆ range (s-1) ∧ #B=#A ∧
             Exact (graph n (cellEdge (bases B s))) s := by
  obtain ⟨p,h,b,e⟩ := cut_after_gap sub (by omega)
  have v := bases_cells (n:=n) (by omega) b (by omega)
  have c := v.spectrum (by omega)
  have z := v.number (by omega) (by rw [bases_count];omega)
  rw [bases_count] at c z
  exact ⟨p,h,b,e,v.back.hamilton,fun {_} => v.degree,c,z⟩

theorem sharp_family (n : ℕ) (hs : 6 ≤ ceil6 n) :
    ∃ G : SimpleGraph (Fin n), G.IsHamiltonian ∧ (∀ [DecidableRel G.Adj], 3 ≤ G.minDegree) ∧
      spectrum G=({4,6} : Finset ℕ) ∪ ladder n (ceil6 n) ∧ #(spectrum G)=ceil6 n+3 := by
  cases n with
  | zero => simp [ceil6] at hs
  | succ n =>
    let r := 6*ceil6 (n+1)-(n+1)
    have e : r ≤ 5 ∧ n+1+r=6*ceil6 (n+1) := by unfold r ceil6;omega
    obtain ⟨p,_,_,_,t⟩ := any_contractions (n:=n) hs
      (range_mono (by omega : r ≤ ceil6 (n+1))) (by rw [card_range];omega)
      (by rw [card_range];omega)
    exact ⟨_,t⟩
end CycleLengths.Example
