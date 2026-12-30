import CycleLengths.PairSlot
import CycleLengths.Bank
namespace CycleLengths.Paired
open Finset Mesh
open scoped Pointwise
variable {ι : Type*} [LinearOrder ι] {I E H : Finset ι} {J T : ι → Row}
  {f a w k : ι → ℕ} {b h g s L c p q : ℕ} {S : Row} {i j : ι}

structure Run (I : Finset ι) (s L c h : ℕ) (a w k : ι → ℕ) (T J : ι → Row) (S : Row) : Prop where
  spec : ∀ i ∈ I, Specs (a i) (k i) c (T i) (J i)
  cap : ∀ i ∈ I, a i+1 ≤ h
  fit : ∀ i ∈ I, s+a i ≤ w i ∧ w i ≤ L
  order : ∀ i ∈ I, ∀ j ∈ I, i < j → w j+a i ≤ w i
  reach : ∀ i ∈ I, ∀ t ∈ T i, ∀ y ∈ ∑ j ∈ prev I i, J j, w i+y-t ∈ S

def shift (I : Finset ι) (w f : ι → ℕ) (i : ι) := w i+∑ j ∈ prev I i, f j

lemma slot_sep (lt : p+q ≤ s) (k : ℕ) : Disjoint (slot s q) (slot p k) := by
  apply disjoint_left.mpr
  intro x hx hy
  have := mem_Ico.mp hx
  have := mem_Ico.mp hy;omega

lemma Run.dis (r : Run I s L c h a w k T J S) :
    (I : Set ι).PairwiseDisjoint (fun i => slot (w i) (a i)) := by
  intro i hi j hj n
  rcases lt_or_gt_of_ne n with u|u
  · exact slot_sep (r.order i hi j hj u) _
  exact (slot_sep (r.order j hj i hi u) _).symm

lemma Run.pay_space (r : Run I s L c h a w k T J S) (u : Choice I J g h E f)
    (sub : H ⊆ I) (fit : ∀ i ∈ H, p+a i ≤ w i ∧ w i ≤ q) :
    ∑ i ∈ H, f i ≤ q-p := by
  let R := fun i => slot (w i) (a i)
  have dis : (H:Set ι).PairwiseDisjoint R := fun _ hi _ hj => r.dis (sub hi) (sub hj)
  have v : H.biUnion R ⊆ Ico p q := by
    intro x hx
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hx
    have := fit i hi
    have := mem_Ico.mp e
    exact mem_Ico.mpr (by omega)
  have t := card_le_card v
  rw [card_biUnion dis,Nat.card_Ico] at t
  apply le_trans _ t
  apply sum_le_sum
  intro i hi
  have := fit i hi
  rw [show R i=slot (w i) (a i) from rfl,slot_size (by omega)]
  exact ((r.spec _ (sub hi)).cost _ (u.ok i (sub hi))).le

lemma Run.shift_le (r : Run I s L c h a w k T J S) (u : Choice I J g h E f)
    (hi : i ∈ I) : shift I w f i ≤ L := by
  have v : ∑ j ∈ prev I i, f j ≤ L-w i := by
    apply r.pay_space u (filter_subset _ _)
    intro j hj
    obtain ⟨e,g⟩ := mem_filter.mp hj
    exact ⟨r.order j e i hi g,(r.fit _ e).2⟩
  have := r.fit _ hi
  unfold shift; omega

lemma Run.shift_order (r : Run I s L c h a w k T J S) (u : Choice I J g h E f)
    (hi : i ∈ I \ E) (hj : j ∈ I) (lt : i < j) :
    shift I w f j+a i ≤ shift I w f i := by
  have m := (mem_sdiff.mp hi).1
  have sub : insert i (prev I i) ⊆ prev I j := by
    refine insert_subset (mem_filter.mpr ⟨m,lt⟩) ?_
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,b.trans lt⟩
  have fit : ∑ t ∈ prev I j \ insert i (prev I i), f t ≤ w i-a i-w j := by
    apply r.pay_space u (sdiff_subset.trans (filter_subset _ _))
    intro t ht
    obtain ⟨e,v⟩ := mem_sdiff.mp ht
    obtain ⟨b,g⟩ := mem_filter.mp e
    have z : i < t := by
      by_contra! no
      apply v
      rcases no.eq_or_lt with eq|l
      · exact mem_insert.mpr (Or.inl eq)
      exact mem_insert_of_mem (mem_filter.mpr ⟨b,l⟩)
    exact ⟨r.order t b j hj g,Nat.le_sub_of_add_le (r.order i m t b z)⟩
  have e : i ∉ prev I i := by simp [prev]
  have := r.order _ m _ hj lt
  unfold shift
  rw [← sum_sdiff sub,sum_insert e,u.off _ hi,zero_add]
  omega

theorem Run.slots (r : Run I s L c h a w k T J S) (u : Choice I J g h E f) :
    let V := fun i => slot (shift I w f i) (a i)
    Budget.Family ((I \ E).image V) (Ico s L) ∧
      (∀ H ∈ (I \ E).image V, #H ≤ h) ∧ Set.InjOn V ↑(I \ E) := by
  intro V
  have fit (i) (hi : i ∈ I) : s+a i ≤ shift I w f i := (r.fit _ hi).1.trans (Nat.le_add_right _ _)
  have dis : (↑(I \ E):Set ι).PairwiseDisjoint V := by
    intro i hi j hj n
    rcases lt_or_gt_of_ne n with lt|lt
    · exact slot_sep (r.shift_order u hi (mem_sdiff.mp hj).1 lt) _
    exact (slot_sep (r.shift_order u hj (mem_sdiff.mp hi).1 lt) _).symm
  have card (i) (hi : i ∈ I \ E) : #(V i)=a i :=
    slot_size ((Nat.le_add_left _ _).trans (fit i (mem_sdiff.mp hi).1))
  have pos (i) (hi : i ∈ I \ E) : (V i).Nonempty :=
    card_pos.mp ((card i hi).symm ▸ (r.spec i (mem_sdiff.mp hi).1).pos)
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro H hH
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hH
    have a₁ := fit i (mem_sdiff.mp hi).1
    have a₂ := r.shift_le u (mem_sdiff.mp hi).1
    intro t ht
    have := mem_Ico.mp ht
    exact mem_Ico.mpr (by omega)
  · intro H m K n ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    obtain ⟨j,hj,rfl⟩ := mem_image.mp n
    exact dis hi hj (fun e => ne (congrArg V e))
  · intro H m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact ⟨_,_,rfl⟩
  · intro H m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact pos i hi
  · intro H m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    rw [card _ hi]
    exact Nat.le_of_succ_le (r.cap _ (mem_sdiff.mp hi).1)
  intro i hi j hj eq
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,hx⟩ := pos i hi
  exact disjoint_left.mp (dis hi hj ne) hx (show x ∈ V j by rwa [← eq])
end CycleLengths.Paired
