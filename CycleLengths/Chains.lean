import CycleLengths.MarkedCredit
import CycleLengths.MixedSavings
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh EvenSums
open scoped Pointwise
variable {V : Type*} {G : SimpleGraph V} {n s t a b g h : ℕ} {P : Segment G n}
  {ι : Type*} {I A : Finset ι} {l r w : ι → ℕ} {U : ι → Row} {F : Row}

def Ordered (I : Finset ι) (l r : ι → ℕ) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → r i < l j ∨ r j < l i

lemma Ordered.sub (d : Ordered I l r) (sub : A ⊆ I) : Ordered A l r :=
  fun i hi j hj => d i (sub hi) j (sub hj)

lemma Ordered.dis (d : Ordered I l r) : (I : Set ι).PairwiseDisjoint (fun i => Icc (l i) (r i)) := by
  intro i hi j hj v
  have := d i hi j hj v
  apply disjoint_left.mpr
  intro x hx hy
  have := mem_Icc.mp hx
  have := mem_Icc.mp hy
  omega

theorem join_savings (d : Ordered I l r) (le : a ≤ b) (bn : b ≤ n)
    (bd : ∀ i ∈ I, a ≤ l i ∧ l i ≤ r i ∧ r i ≤ b)
    (use : ∀ i ∈ I, ∀ z ∈ U i, P.Saving (l i) (r i) z)
    (inSum : s ∈ ∑ i ∈ I, U i) : P.Saving a b s := by
  classical
  induction I using Finset.strongInductionOn generalizing s a with
  | _ I ih =>
    by_cases ne : I.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne,sum_empty] at inSum
      have : s=0 := by simpa using inSum
      exact this.symm ▸ Saving.zero P le bn
    obtain ⟨i,hi,mn⟩ := exists_min_image I l ne
    have sub := erase_subset i I
    obtain ⟨a₁,a₂,a₃⟩ := bd _ hi
    have rest (j) (hj : j ∈ I.erase i) : r i ≤ l j ∧ l j ≤ r j ∧ r j ≤ b := by
      have := mn j (sub hj)
      have := d i hi j (sub hj) (mem_erase.mp hj).1.symm
      have := bd j (sub hj)
      omega
    rw [← add_sum_erase I U hi] at inSum
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp inSum
    have q := ih (I.erase i) (erase_ssubset hi) (d.sub sub) a₃ rest
      (fun j hj => use _ (sub hj)) hy
    exact ((use _ hi _ hx).extend a₁ le_rfl (a₃.trans bn)).join q

def doneBy (I : Finset ι) (r : ι → ℕ) (t : ℕ) := I.filter fun i => r i ≤ t

def accum (I : Finset ι) (r w : ι → ℕ) (t : ℕ) := ∑ i ∈ doneBy I r t, w i

def within (I : Finset ι) (l r : ι → ℕ) (s t : ℕ) :=
  I.filter fun i => s ≤ l i ∧ r i ≤ t

lemma accum_mono (I : Finset ι) (r w : ι → ℕ) : Monotone (accum I r w) := by
  intro s t st
  exact sum_le_sum_of_subset (filter_subset_filter _ (Subset.refl _) |>.trans
    (show doneBy I r s ⊆ doneBy I r t from fun _ hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans st⟩))

structure Chain (P : Segment G n) (I : Finset ι) (l r w : ι → ℕ) (U : ι → Row)
    (g h : ℕ) (F : Row) : Prop where
  sep : Ordered I l r
  bd : ∀ i ∈ I, l i < r i ∧ r i ≤ n ∧ r i-l i ≤ h
  amt : ∀ i ∈ I, w i ≤ r i-l i
  room : ∀ i ∈ I, w i + #(Icc (l i) (r i) ∩ F) ≤ r i-l i+1
  use : ∀ i ∈ I, ∀ z ∈ U i, P.Saving (l i) (r i) z
  mix : Mixed I U w g h

lemma Chain.sub (c : P.Chain I l r w U g h F) (e : A ⊆ I) : P.Chain A l r w U g h F :=
  ⟨c.sep.sub e,fun _ hi => c.bd _ (e hi),fun _ hi => c.amt _ (e hi),fun _ hi => c.room _ (e hi),
    fun _ hi => c.use _ (e hi),c.mix.sub e⟩

lemma Chain.save (c : P.Chain I l r w U g h F) (st : s ≤ t) (tn : t ≤ n)
    (fit : ∀ i ∈ I, s ≤ l i ∧ r i ≤ t) {x} (e : x ∈ ∑ i ∈ I, U i) :
    P.Saving s t x :=
  join_savings c.sep st tn (fun i h => ⟨(fit i h).1,(c.bd _ h).1.le,(fit i h).2⟩) c.use e

lemma Chain.zero (c : P.Chain I l r w U g h F) : accum I r w 0 = 0 := by
  apply sum_eq_zero
  intro i hi
  obtain ⟨hi,e⟩ := mem_filter.mp hi
  have := (c.bd _ hi).1
  omega

lemma Chain.complete (c : P.Chain I l r w U g h F) : accum I r w n = ∑ i ∈ I, w i := by
  rw [accum,doneBy,filter_true_of_mem (fun _ hi => (c.bd _ hi).2.1)]

lemma Chain.amount (c : P.Chain I l r w U g h F)
    (fit : ∀ i ∈ I, r i ≤ t) : ∑ i ∈ I, w i ≤ t := by
  have sub : I.biUnion (fun i => Ico (l i) (r i)) ⊆ range t := by
    intro x hx
    obtain ⟨i,h,e⟩ := mem_biUnion.mp hx
    exact mem_range.mpr ((mem_Ico.mp e).2.trans_le (fit i h))
  have d : (I:Set ι).PairwiseDisjoint (fun i => Ico (l i) (r i)) :=
    fun _ a _ b v => (c.sep.dis a b v).mono Ico_subset_Icc_self Ico_subset_Icc_self
  have le := card_le_card sub
  rw [card_range,card_biUnion d] at le
  exact (sum_le_sum (fun i h => by rw [Nat.card_Ico];exact c.amt i h)).trans le

lemma Chain.bound (c : P.Chain I l r w U g h F) (t : ℕ) : accum I r w t ≤ t :=
  (c.sub (show doneBy I r t ⊆ I from filter_subset _ _)).amount (fun _ hi => (mem_filter.mp hi).2)
end CycleLengths.Segment
