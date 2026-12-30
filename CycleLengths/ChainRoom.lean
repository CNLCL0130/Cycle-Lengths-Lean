import CycleLengths.Chains

namespace CycleLengths.Segment
open SimpleGraph Finset Mesh EvenSums
open scoped Pointwise
variable {V : Type*} {G : SimpleGraph V} {n s t a b g h : ℕ} {P : Segment G n}
  {ι : Type*} {I : Finset ι} {l r w : ι → ℕ} {U : ι → Row} {F : Row}

lemma Chain.free (c : P.Chain I l r w U g h F) (st : s ≤ t)
    (fit : ∀ i ∈ I, s ≤ l i ∧ r i ≤ t) : (∑ i ∈ I, w i) + #(Ico s t ∩ F) + s ≤ t+1 := by
  let J := fun i => Icc (l i) (r i) \ F
  have count (i) (hi : i ∈ I) : w i ≤ #(J i) := by
    have v := card_sdiff_add_card_eq_card
      (show Icc (l i) (r i) ∩ F ⊆ Icc (l i) (r i) from inter_subset_left)
    rw [sdiff_inter_self_left,Nat.card_Icc] at v
    have := c.room i hi
    have := c.bd i hi
    unfold J
    omega
  have dis : (I:Set ι).PairwiseDisjoint J :=
    fun _ a _ b v => (c.sep.dis a b v).mono sdiff_subset sdiff_subset
  have sub : I.biUnion J ⊆ Icc s t \ (Ico s t ∩ F) := by
    intro x hx
    obtain ⟨i,hi,z⟩ := mem_biUnion.mp hx
    obtain ⟨g,f⟩ := mem_sdiff.mp z
    have := fit i hi
    have := mem_Icc.mp g
    exact mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),fun h => f (mem_inter.mp h).2⟩
  have v := card_sdiff_add_card_eq_card
    (show Ico s t ∩ F ⊆ Icc s t from inter_subset_left.trans Ico_subset_Icc_self)
  rw [Nat.card_Icc] at v
  have a := sum_le_sum count
  rw [← card_biUnion dis] at a
  have := a.trans (card_le_card sub)
  omega

lemma Chain.cut (c : P.Chain I l r w U g h F) (st : s ≤ t) :
    let z := ∑ i ∈ within I l r s t, w i
    accum I r w s + z ≤ accum I r w t ∧ accum I r w t ≤ accum I r w s + z + h := by
  classical
  let A := doneBy I r t \ doneBy I r s
  let D := within I l r s t
  have sub : D ⊆ A := by
    intro i hi
    obtain ⟨hi,le,bd⟩ := mem_filter.mp hi
    have := (c.bd i hi).1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,bd⟩,fun e => by have := (mem_filter.mp e).2;omega⟩
  have cross (i) (hi : i ∈ A \ D) : i ∈ I ∧ l i < s ∧ s < r i := by
    obtain ⟨p,q⟩ := mem_sdiff.mp hi
    obtain ⟨a,b⟩ := mem_sdiff.mp p
    obtain ⟨g,h⟩ := mem_filter.mp a
    exact ⟨g,lt_of_not_ge (fun v => q (mem_filter.mpr ⟨g,v,h⟩)),
      lt_of_not_ge (fun v => b (mem_filter.mpr ⟨g,v⟩))⟩
  have one : #(A \ D) ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨p,l₁,r₁⟩ := cross i hi
    obtain ⟨q,l₂,r₂⟩ := cross j hj
    by_contra e
    have := c.sep i p j q e
    omega
  have lost : ∑ i ∈ A \ D, w i ≤ h := by
    apply (sum_le_card_nsmul _ _ h (fun i hi =>
      (c.amt _ (cross i hi).1).trans (c.bd _ (cross i hi).1).2.2)).trans
    rw [smul_eq_mul]
    exact (Nat.mul_le_mul_right h one).trans (one_mul h).le
  have v : doneBy I r s ⊆ doneBy I r t :=
    fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans st⟩
  have a : (∑ i ∈ A, w i)+accum I r w s=accum I r w t := sum_sdiff v
  have b := sum_sdiff (f:=w) sub
  change accum I r w s + (∑ i ∈ D, w i) ≤ _ ∧ _ ≤ accum I r w s + (∑ i ∈ D, w i) + h
  omega

lemma Chain.step (c : P.Chain I l r w U g h F) (st : s ≤ t) :
    accum I r w t + #(Ico s t ∩ F)+s ≤ accum I r w s+t+(h+1) := by
  have d := c.sub (show within I l r s t ⊆ I from filter_subset _ _)
  have u := d.free st (fun _ hi => (mem_filter.mp hi).2)
  have := (c.cut st).2
  omega

def slack (g h : ℕ) := waste g h + h + 1

theorem Chain.reserve (c : P.Chain I l r w U g h F) :
    P.Reserve F (accum I r w) (slack g h) := by
  refine ⟨c.zero,accum_mono _ _ _,fun t _ => c.bound t,?_,?_,?_⟩
  · intro s t st _
    have := c.step st
    unfold slack;omega
  · intro s t st tn
    have d := c.sub (show within I l r s t ⊆ I from filter_subset _ _)
    obtain ⟨x,hx,l,u⟩ := d.mix.all.2.1
    have := c.cut st
    exact ⟨x,d.save st tn (fun _ hi => (mem_filter.mp hi).2) hx,by omega,by unfold slack;omega⟩
  intro t tn
  have d := c.sub (show doneBy I r t ⊆ I from filter_subset _ _)
  obtain ⟨E,sz,v⟩ := d.mix.all.1
  exact ⟨E,by unfold slack;omega,fun x hx p m => d.save (Nat.zero_le _) tn
    (fun _ hi => ⟨Nat.zero_le _,(mem_filter.mp hi).2⟩) (v x hx p m)⟩
end CycleLengths.Segment
