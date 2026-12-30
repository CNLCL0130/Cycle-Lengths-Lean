import CycleLengths.Anchor

namespace CycleLengths.Segment
open SimpleGraph Finset Mesh Raise
variable {V : Type*} {G : SimpleGraph V} {n B k m M D L e K h : ℕ}
  {P : Segment G n} {C I J : Row} {A : ℕ → ℕ} {E : ℕ → Row} {β : ℚ}

structure Earlier (P : Segment G n) (C : Row) (E : ℕ → Row) : Prop where
  dis : (C : Set ℕ).PairwiseDisjoint E
  bound : ∀ i ∈ C, i ≤ n
  edge : ∀ i ∈ C, ∀ x ∈ E i, x < i ∧ G.Adj (P.v x) (P.v i)

def major (k : ℕ) (J C : Row) (E : ℕ → Row) := C.filter (fun i => #J ≤ k*#(J ∩ E i))

lemma Earlier.union (c : P.Earlier C E) (J : Row) : #(J ∩ C.biUnion E) = leafCount J C E := by
  rw [inter_biUnion,card_biUnion]
  · rfl
  exact fun _ ha _ hb ne => (c.dis ha hb ne).mono inter_subset_right inter_subset_right

lemma Earlier.loss (c : P.Earlier C E) (sz : #C ≤ m) (k : ℕ) (J : Row) :
    k*#(J ∩ C.biUnion E) ≤ k*leafCount J (major k J C E) E + m*#J := by
  let I := major k J C E
  have sub : I ⊆ C := filter_subset _ _
  have s : #(C \ I) ≤ m := (card_le_card sdiff_subset).trans sz
  have le : k*leafCount J (C \ I) E ≤ m*#J := by
    rw [leafCount,mul_sum]
    apply (sum_le_card_nsmul _ _ #J ?_).trans
    · rw [smul_eq_mul];exact Nat.mul_le_mul_right _ s
    intro i hi
    obtain ⟨p,q⟩ := mem_sdiff.mp hi
    exact le_of_not_ge (fun h => q (mem_filter.mpr ⟨p,h⟩))
  rw [c.union,leafCount,← sum_sdiff sub,Nat.mul_add,add_comm]
  exact Nat.add_le_add_left le _

lemma Earlier.cell (c : P.Earlier C E) (sz : #C ≤ m)
    (u : Tuning k m M D L e K β) (int : Interval J)
    (size : cutoff k m M L e K ≤ #J)
    (cl : ∀ i ∈ C, Clean M (refinement K L) β (E i) J) (miss : Disjoint J C) :
    P.MarkedCell k m M D L e K β (leftEnd J) #J J (major k J C E) E := by
  let I := major k J C E
  have sub : I ⊆ C := filter_subset _ _
  have a : leafCount J I E ≤ #(J ∩ C.biUnion E) := by
    rw [c.union]
    exact sum_le_sum_of_subset sub
  refine ⟨u,cell_repr int,size,(card_le_card sub).trans sz,a.trans (card_le_card inter_subset_left),
    ?_,fun i hi x hx => (c.edge _ (sub hi) _ (mem_inter.mp hx).2).2,
    fun i hi => cl _ (sub hi),fun i hi => (mem_filter.mp hi).2⟩
  intro i hi
  have t : #J ≤ k*#(J ∩ E i) := (mem_filter.mp hi).2
  have p : 0<#J := by unfold cutoff at size;have := u.plan.kp;omega
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (p.trans_le t))
  have m := c.edge _ (sub hi) x (mem_inter.mp hx).2
  have l := (mem_Ico.mp ((show J ⊆ Ico (leftEnd J) (leftEnd J+#J) from (cell_repr int).le)
    (mem_inter.mp hx).1)).1
  refine ⟨?_,c.bound _ (sub hi)⟩
  by_contra! h
  exact disjoint_left.mp miss ((show Ico (leftEnd J) (leftEnd J+#J) ⊆ J from (cell_repr int).ge)
    (mem_Ico.mpr ⟨by omega,h⟩)) (sub hi)

lemma Earlier.clusters (c : P.Earlier C E) (sz : #C ≤ m)
    (u : Tuning k m M D L e K β) (int : Interval J)
    (size : cutoff k m M L e K ≤ #J) (bd : #J ≤ h)
    (cl : ∀ i ∈ C, Clean M (refinement K L) β (E i) J) (miss : Disjoint J C)
    (r : P.Reserve (C.biUnion E) A B) :
    ∃ (R : Row) (U : Finset Row), P.Anchor J A B R ∧ Budget.Family U R ∧ #U ≤ K ∧
      k*#(J ∩ C.biUnion E) ≤ k*Budget.total P.savings U+(2*m+3)*#J+
        k*(10*B+4+debit A h B (leftEnd J) #J) := by
  have loss := c.loss sz k J
  let I := major k J C E
  by_cases ne : I.Nonempty
  · have d := c.cell sz u int size cl miss
    let y := leftEnd J+#J-inset #J k
    let x := leftEnd J+inset #J k
    obtain ⟨j,q,s,g⟩ := d.choose (y:=y) ne rfl
    have cnt : leafCount J I E ≤ #(J ∩ C.biUnion E) := by
      rw [c.union]
      exact sum_le_sum_of_subset (filter_subset _ _)
    obtain ⟨U,f,v,t⟩ := d.band (x:=x) s g rfl rfl bd r cnt
    exact ⟨_,U,d.anchor (x:=x) s rfl rfl A B,f,v,by linarith⟩
  have a : leafCount J (major k J C E) E=0 := by
    change leafCount J I E=0
    simp [leafCount,not_nonempty_iff_eq_empty.mp ne]
  rw [a,Nat.mul_zero,zero_add] at loss
  refine ⟨∅,∅,Or.inl rfl,Budget.Family.empty _,by simp,?_⟩
  exact loss.trans (le_trans ((Nat.mul_le_mul_right #J (by omega : m ≤ 2*m+3)).trans
    (Nat.le_add_left _ _)) (Nat.le_add_right _ _))
end CycleLengths.Segment
