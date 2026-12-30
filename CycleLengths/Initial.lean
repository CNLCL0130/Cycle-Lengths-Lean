import CycleLengths.PackedNu

namespace CycleLengths.Segment
open SimpleGraph Finset Mesh EvenSums
open scoped Pointwise
variable {V : Type*} {G : SimpleGraph V} {n a g h s : ℕ} {P : Segment G n}
  {ι : Type*} {I : Finset ι} {l r w : ι → ℕ} {U : ι → Row} {F : Row}

theorem sum_iff : s ∈ ∑ i ∈ I, U i ↔
    ∃ f : ι → ℕ, (∀ i ∈ I, f i ∈ U i) ∧ ∑ i ∈ I, f i=s := by
  classical
  induction I using Finset.induction_on generalizing s with
  | empty => simp [eq_comm]
  | @insert i I out ih =>
    rw [sum_insert out,mem_add]
    constructor
    · rintro ⟨u,hu,t,ht,rfl⟩
      obtain ⟨f,hf,rfl⟩ := ih.mp ht
      refine ⟨Function.update f i u,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simpa
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj out)]
        exact hf j hj
      rw [sum_insert out,Function.update_self]
      exact congrArg (u+·) (sum_congr rfl fun _ hj => Function.update_of_ne (ne_of_mem_of_not_mem hj out) _ _)
    rintro ⟨f,hf,rfl⟩
    exact ⟨_,hf i (mem_insert_self _ _),_,ih.mpr ⟨f,fun _ hj => hf _ (mem_insert_of_mem hj),rfl⟩,
      (sum_insert out).symm⟩

def doubleWeight (I : Finset ι) (U : ι → Row) (w : ι → ℕ) :=
  (∑ i ∈ I, w i)+(∑ i ∈ firstGroup I U, w i)

lemma Chain.initial (c : P.Chain I l r w U g h F) :
    ∃ a ∈ ∑ i ∈ I, U i, a ≤ (∑ i ∈ I, w i) ∧ (∑ i ∈ I, w i) ≤ a+waste g h ∧
      doubleWeight I U w ≤ 2*Budget.num P.savings (Ico 0 a)+3*waste g h+2 := by
  obtain ⟨_,⟨a,ha,l',u'⟩,b⟩ := c.mix.all
  let R := ∑ i ∈ I, w i
  let T := ∑ i ∈ I, U i
  have sub : upto R T ⊆ (Ico 0 a ∩ P.savings) ∪ Icc a R := by
    intro x hx
    obtain ⟨k,t⟩ := mem_inter.mp hx
    have := mem_Icc.mp k
    by_cases e : x < a
    · have v := c.save (Nat.zero_le n) le_rfl (fun _ hi => ⟨Nat.zero_le _,(c.bd _ hi).2.1⟩) t
      exact mem_union_left _ (mem_inter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,e⟩,v.full⟩)
    exact mem_union_right _ (mem_Icc.mpr (by omega))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc] at le
  unfold R T at le
  exact ⟨a,ha,l',u',by unfold doubleWeight Budget.num;omega⟩

lemma doubleWeight_eq (I : Finset ι) (U : ι → Row) (w : ι → ℕ) :
    doubleWeight I U w = ∑ i ∈ I, (w i+if (U i).gcd id=1 then w i else 0) := by
  rw [doubleWeight,firstGroup,sum_filter,sum_add_distrib]
end CycleLengths.Segment
