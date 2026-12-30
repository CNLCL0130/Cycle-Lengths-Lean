import CycleLengths.Chord

/-! Finite substitute for the averaging argument in Section 4.
Partition the starting positions into 64 blocks. Insert the unit arcs in one
block, charging all conflicts to the edges in a slightly longer block. -/
namespace CycleLengths
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n k : ℕ} {A B : Finset Arc}

def width (n : ℕ) := n/64+1
def localUnits (n k : ℕ) (A : Finset Arc) := A.filter fun i => src i / width n = k

lemma rich_block (hn : 100000 ≤ n) (ha : ceil6 n ≤ #A+n/100000)
    (hs : ∀ i ∈ A, src i < n) : ∃ k, n/10000 ≤ #(localUnits n k A) := by
  have maps : ∀ i ∈ A, src i / width n ∈ range 64 := by
    intro i hi
    have := hs i hi
    rw [mem_range,Nat.div_lt_iff_lt_mul (by unfold width;omega : 0 < width n)]
    unfold width
    omega
  by_contra! bad
  have e := card_le_mul_card_image_of_maps_to (f := fun i => src i / width n)
    maps (n/10000) (fun k _ => (bad k).le)
  rw [card_range] at e
  have := ceil6_spec n
  omega

def enlarged (n k : ℕ) :=
  (range (width n + 4*(n/10000)+2)).image (rot n (k*width n+n-2*(n/10000)))

lemma near_conflict {i j : Arc} (hj : src j / width n = k) (uj : wt j=1)
    (wi : wt i ≤ n/10000) (cross : ¬ Disjoint (Ed n i) (Ed n j)) :
    Ed n i ⊆ enlarged n k := by
  obtain ⟨e,hi,hj'⟩ := not_disjoint_iff.mp cross
  obtain ⟨x,hx,hxe⟩ := mem_image.mp hi
  obtain ⟨y,hy,hye⟩ := mem_image.mp hj'
  rw [mem_range] at hx hy
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  rw [mem_range] at hz
  have kl : k*width n ≤ src j := by rw [← hj];exact Nat.div_mul_le_self _ _
  have ku : src j < k*width n + width n := by
    rw [← Nat.succ_mul,← hj]
    exact (Nat.div_lt_iff_lt_mul (by unfold width;omega : 0 < width n)).mp (by omega)
  apply mem_image.mpr
  refine ⟨src j-k*width n+y+2*(n/10000)-x+z,mem_range.mpr (by omega),?_⟩
  unfold rot at *
  rw [show k * width n + n - 2 * (n / 10000) +
      (src j - k * width n + y + 2 * (n / 10000) - x + z) =
        src j+y+(n+z-x) by omega]
  rw [← Nat.mod_add_mod, hye,← hxe,Nat.mod_add_mod,
    show src i+x+(n+z-x) = src i+z+n by omega,Nat.add_mod_right]

lemma merge_packs (a : Packing n A) (b : Packing n B)
    (h : ∀ i ∈ A, ∀ j ∈ B, Disjoint (Ed n i) (Ed n j)) : Packing n (A ∪ B) := by
  intro i hi j hj ne
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact a i hi j hj ne
  · exact h i hi j hj
  · exact (h j hj i hi).symm
  · exact b i hi j hj ne

namespace RingOrder
variable (C : RingOrder G n)

theorem mix [Fintype V] (hn : 100000 ≤ n) (ha : C.Many A)
    (large : ceil6 n ≤ #A+n/100000) (v : ∀ i ∈ B, C.Valid i) (pb : Packing n B)
    (small : ∀ i ∈ B, wt i ≤ n/10000) :
    2 * W B ≤ 2 * #(spectrum G) + width n + 4*(n/10000)+2 := by
  classical
  obtain ⟨k,hk⟩ := rich_block hn large (fun i hi => (ha.2 i hi).1.1)
  let T := localUnits n k A
  have st : T ⊆ A := filter_subset _ _
  let F := B.filter (fun i => ∀ j ∈ T, Disjoint (Ed n i) (Ed n j))
  have sf : F ⊆ B := filter_subset _ _
  have sd : B \ F ⊆ B := sdiff_subset
  have dis : ∀ i ∈ F, ∀ j ∈ T, Disjoint (Ed n i) (Ed n j) :=
    fun i hi => (mem_filter.mp hi).2
  have loss : (B \ F).biUnion (Ed n) ⊆ enlarged n k := by
    intro x hx
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hx
    obtain ⟨ib,nn⟩ := mem_sdiff.mp hi
    have bad : ¬ ∀ j ∈ T, Disjoint (Ed n i) (Ed n j) := fun h => nn (mem_filter.mpr ⟨ib,h⟩)
    push_neg at bad
    obtain ⟨j,hj,g⟩ := bad
    exact near_conflict (mem_filter.mp hj).2 (ha.2 j (st hj)).2 (small i ib) g hm
  have count := (card_le_card loss).trans (card_image_le.trans (card_range _).le)
  rw [edge_count (fun i hi => (v i (sd hi)).1)
       (fun i hi => by have := (v i (sd hi)).2.2.1;omega) (pb.restrict sd)] at count
  have vv : ∀ i ∈ F ∪ T, C.Valid i := by
    intro i h
    exact (mem_union.mp h).elim (fun h => v i (sf h)) (fun h => (ha.2 i (st h)).1)
  have pack := merge_packs (pb.restrict sf) (ha.1.restrict st) dis
  have unit : T ⊆ units wt (F ∪ T) := fun i hi => mem_filter.mpr
    ⟨mem_union_right _ hi,(ha.2 i (st hi)).2⟩
  have bound : ∀ i ∈ F ∪ T, wt i ≤ #(units wt (F ∪ T))+1 := by
    have h := le_trans hk (card_le_card unit)
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (small i (sf hi)).trans (by omega)
    rw [(ha.2 i (st hi)).2];omega
  have ladd := card_le_card (C.ladder_subset (by omega) vv pack bound)
  have room := C.weight_room (by omega) vv pack
  rw [ladder_card (by omega)] at ladd
  have monot : W F ≤ W (F ∪ T) := sum_le_sum_of_subset subset_union_left
  have split : W (B \ F) + W F = W B := sum_sdiff sf
  omega

theorem finish [Fintype V] (hn : 100000 ≤ n) (ha : C.Many A)
    (large : ceil6 n ≤ #A+n/100000) (v : ∀ i ∈ B, C.Valid i) (pb : Packing n B)
    (small : ∀ i ∈ B, wt i ≤ n/10000)
    (award : Award wt B n (HasLength G 4 ∧ HasLength G 6)) :
    ceil6 n + 3 ≤ #(spectrum G) := by
  by_contra! bad
  have cost := C.mix hn ha large v pb small
  unfold width at cost
  have cv : n ≤ 5*W B + #(units wt B) := award.1
  have ub : #(units wt B) ≤ W B := unit_bound fun i hi => (v i hi).2.1
  have cs := ceil6_spec n
  have slack : 5 * W B < n := by omega
  have eq := award.2 slack
  have ladder' := C.ladder_subset (by omega) v pb
    (fun i hi => (small i hi).trans (by omega))
  have two : ({4,6} : Finset ℕ) ⊆ spectrum G := by
    exact insert_subset (mem_spectrum.mpr eq.1) (singleton_subset_iff.mpr (mem_spectrum.mpr eq.2))
  have dis : Disjoint ({4,6} : Finset ℕ) (ladder n (W B)) := by
    refine disjoint_left.mpr ?_
    intro i hi e
    have := ladder_range e
    simp at hi
    omega
  have c := card_le_card (union_subset two ladder')
  rw [card_union_of_disjoint dis,ladder_card (by omega),show #({4,6} : Finset ℕ)=2 by decide] at c
  omega
end RingOrder
end CycleLengths
