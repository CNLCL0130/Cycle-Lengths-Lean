import CycleLengths.Leaves
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh Raise
variable {V : Type*} {G : SimpleGraph V} {n B k m M D L e K h t : ℕ}
  {P : Segment G n} {C : Row} {A : ℕ → ℕ} {E : ℕ → Row} {β : ℚ}
  {T Z : Finset Row}

theorem Earlier.combine (c : P.Earlier C E) (sz : #C ≤ m)
    (u : Tuning k m M D L e K β) (tile : Tiling T (range (n+1))) (sub : Z ⊆ T)
    (bounded : #Z ≤ t) (large : ∀ J ∈ Z, cutoff k m M L e K ≤ #J)
    (bd : ∀ J ∈ Z, #J ≤ h)
    (cl : ∀ J ∈ Z, ∀ i ∈ C, Clean M (refinement K L) β (E i) J)
    (miss : ∀ J ∈ Z, Disjoint J C) (r : P.Reserve (C.biUnion E) A B) :
    ∃ F, Budget.Family F (Ico (A n) n) ∧ #F ≤ t*K ∧
      k*(∑ J ∈ Z, #(J ∩ C.biUnion E)) ≤ k*Budget.total P.savings F+
        (2*m+3)*(n+1)+k*(t*(10*B+4)+(2*h+B)) := by
  classical
  have step := fun J (hj : J ∈ Z) =>
    c.clusters sz u (tile.int J (sub hj)) (large J hj) (bd J hj) (cl J hj) (miss J hj) r
  choose! R U anc fam cap gain using step
  have pos (J) (hj : J ∈ Z) : 0<#J := by
    have g := large J hj
    unfold cutoff at g
    have := u.plan.kp
    omega
  have d := anchors (U:=Z) r (fun _ hi _ hj => tile.dis (sub hi) (sub hj))
    (fun j hj => tile.int j (sub hj)) pos anc
  obtain ⟨g,dis⟩ := Budget.Family.merge fam d (fun i hi => Anchor.sub r (anc i hi))
  refine ⟨Z.biUnion U,g,(card_biUnion_le_card_mul _ _ _ cap).trans (Nat.mul_le_mul_right K bounded),?_⟩
  have eq : Budget.total P.savings (Z.biUnion U) = ∑ J ∈ Z, Budget.total P.savings (U J) :=
    sum_biUnion dis
  have a := sum_le_sum gain
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_add_distrib,sum_const,smul_eq_mul] at a
  rw [eq]
  exact a.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (family_sum_le tile sub)) _) (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_right _ bounded) (debit_sum r.mono tile sub h B))))

lemma Earlier.count (c : P.Earlier C E) (t : Tiling T (range (n+1))) :
    ∑ J ∈ T, #(J ∩ C.biUnion E) = #(C.biUnion E) := by
  have sub : C.biUnion E ⊆ range (n+1) := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_range.mpr (((c.edge _ hi x hx).1.trans_le (c.bound _ hi)).trans (Nat.lt_succ_self _))
  rw [pieces_sum t,inter_eq_right.mpr sub]
end CycleLengths.Segment
