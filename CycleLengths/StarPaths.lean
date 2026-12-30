import CycleLengths.Realize

namespace CycleLengths.Segment
open SimpleGraph Finset Mesh Raise
variable {V : Type*} {G : SimpleGraph V} {n y j q l k m e K D L o s M N : ℕ} {P : Segment G n}
  {I J : Row} {E : ℕ → Row} {β : ℚ}

def leafCount (J I : Row) (E : ℕ → Row) := ∑ i ∈ I, #(J ∩ E i)

structure MarkedCell (P : Segment G n) (k m M D L e K : ℕ) (β : ℚ)
    (l N : ℕ) (J I : Row) (E : ℕ → Row) : Prop where
  param : Tuning k m M D L e K β
  cell : J=Ico l (l+N)
  big : cutoff k m M L e K ≤ N
  size : #I ≤ m
  sum : leafCount J I E ≤ N
  late : ∀ i ∈ I, l+N ≤ i ∧ i ≤ n
  edge : ∀ i ∈ I, ∀ p ∈ J ∩ E i, G.Adj (P.v p) (P.v i)
  clean : ∀ i ∈ I, Clean M (refinement K L) β (E i) J
  rich : ∀ i ∈ I, N ≤ k*#(J ∩ E i)

theorem MarkedCell.savings (h : P.MarkedCell k m M D L e K β l N J I E)
    (a : P.Suffix I y j q) (hy : y=l+N-inset N k)
    (pre : P.Saving 0 l s) (origin : o+y+q=n+s) :
    ∃ F, Tiling F (Ico o (o+(N-2*inset N k))) ∧ #F ≤ K ∧
      k*leafCount J I E ≤ k*(∑ H ∈ F, Budget.credit P.savings H)+(m+3)*N+2*k := by
  subst y
  letI : NeZero M := ⟨h.param.plan.cfg.mp.ne'⟩
  have w := (h.param.width h.big).2.2.2
  have hj := a.mem
  have massEq : leafCount J I E = mass J (E j) (I.erase j) E :=
    (add_sum_erase I (fun i => #(J ∩ E i)) hj).symm
  rw [massEq]
  refine star_estimate (X:=E j) (I:=I.erase j) (E:=E) (o:=o) (S:=P.savings) h.param h.big h.cell ((card_le_card (erase_subset _ _)).trans h.size)
    (by rw [← massEq];exact h.sum) (h.clean _ hj) (h.rich _ hj)
    (fun i hi => h.clean i (mem_erase.mp hi).2) (fun i hi => h.rich i (mem_erase.mp hi).2) ?_
  intro z slots
  exact a.attainable (β:=β) (M:=M) (t:=inset N k) (Q:=halfWidth N k m) (z:=z) (E:=E) h.cell rfl (by omega) h.late h.edge pre origin slots

lemma MarkedCell.choose (h : P.MarkedCell k m M D L e K β l N J I E)
    (ne : I.Nonempty) (hy : y=l+N-inset N k) :
    ∃ j q, P.Suffix I y j q ∧ q+(l+N) ≤ n := by
  have after (i) (hi : i ∈ I) : y ≤ i ∧ i ≤ n := by have := h.late _ hi;omega
  obtain ⟨j,q,a⟩ := P.shortest ne after
  have := a.direct a.mem a.start a.last
  have := h.late j a.mem
  exact ⟨j,q,a,by omega⟩
end CycleLengths.Segment
