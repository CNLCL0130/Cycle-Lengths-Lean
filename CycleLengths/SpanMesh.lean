import CycleLengths.Additive
import CycleLengths.Subdivision
namespace CycleLengths.Mesh
open Finset
variable {ι : Type*} {n q u e d m : ℕ} {S : Finset Row} {E J X : Row}

def linkBand (n q u : ℕ) (T : Finset ι) (f : ι → ℕ) :=
  T.filter fun x => n ≤ u*f x ∧ q*f x ≤ n

lemma separate_bands {v w : ℕ} (hn : 0<n) (gap : u<v) (T : Finset ι) (f : ι → ℕ) :
    Disjoint (linkBand n q u T f) (linkBand n v w T f) := by
  apply disjoint_left.mpr
  intro i hi g
  have l := (mem_filter.mp hi).2.1
  have r := (mem_filter.mp g).2.2
  have p := Nat.pos_of_mul_pos_left (hn.trans_le l)
  exact not_le.mpr (Nat.mul_lt_mul_of_pos_right gap p) (r.trans l)

/-- A mesh with small density exceptions and few intermediate spans. The same
list works for every length of the line, every family of colours and all links. -/
theorem scales_aux (ι : Type*) (e d m : ℕ) (U : ℕ → ℕ) (up : ∀ q, 0<U q) (i B : ℕ) :
    ∃ Q : Row, (∀ q ∈ Q, B<q ∧ ∃ j : ℕ, q=2^j) ∧
      ∀ n : ℕ, 0<n → ∀ S : Finset Row, #S ≤ m →
      ∀ (T : Finset ι) (f : ι → ℕ), d*#T ≤ i*n →
      ∃ q ∈ Q, d*#(exceptions n q e (U q) S) ≤ n ∧ d*#(linkBand n q (U q) T f) ≤ n := by
  classical
  induction i generalizing B with
  | zero =>
    obtain ⟨Q,hQ,r⟩ := lemma3_7 e d B m U up
    refine ⟨Q,hQ,?_⟩
    intro n hn S hS T f t
    obtain ⟨q,hq,u⟩ := r n hn S hS
    exact ⟨q,hq,u,(Nat.mul_le_mul_left d (card_le_card (filter_subset _ _))).trans (by omega)⟩
  | succ i ih =>
    obtain ⟨F,hF,r⟩ := lemma3_7 e d B m U up
    let Z := max B (F.sup U)
    obtain ⟨Q,hQ,l⟩ := ih Z
    refine ⟨F ∪ Q,?_,?_⟩
    · intro q hq
      rcases mem_union.mp hq with b|b
      · exact hF q b
      exact ⟨(le_max_left B _).trans_lt (hQ q b).1,(hQ q b).2⟩
    intro n hn S hS T f t
    obtain ⟨p,hp,u⟩ := r n hn S hS
    let A := linkBand n p (U p) T f
    by_cases small : d*#A ≤ n
    · exact ⟨p,mem_union_left _ hp,u,small⟩
    have s : A ⊆ T := filter_subset _ _
    have b : d*#(T \ A) ≤ i*n := by
      have z := congrArg (d*·) (card_sdiff_add_card_eq_card s)
      dsimp at z
      rw [Nat.mul_add] at z
      rw [Nat.succ_mul] at t
      omega
    obtain ⟨q,hq,a,c⟩ := l n hn S hS _ f b
    have gap := (le_sup (f:=U) hp).trans_lt ((le_max_right B _).trans_lt (hQ _ hq).1)
    have dis : Disjoint A (linkBand n q (U q) T f) := separate_bands hn gap _ _
    have sub : linkBand n q (U q) T f ⊆ linkBand n q (U q) (T \ A) f := by
      intro x hx
      obtain ⟨h,v⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,fun g => disjoint_left.mp dis g hx⟩,v⟩
    exact ⟨q,mem_union_right _ hq,a,(Nat.mul_le_mul_left _ (card_le_card sub)).trans c⟩

lemma exception_cover {x : ℕ} (h : x ∈ exceptions n q e u S) :
    ∃ J : Row, x ∈ J ∧ J ⊆ exceptions n q e u S ∧ J ⊆ range n ∧ Interval J ∧ n ≤ u*#J := by
  classical
  obtain ⟨X,hX,hx⟩ := mem_biUnion.mp h
  obtain ⟨J,hJ,g⟩ := mem_biUnion.mp hx
  obtain ⟨a,b,c,_⟩ := (mem_filter.mp hJ).2
  exact ⟨J,g,fun i hi => mem_biUnion.mpr ⟨X,hX,mem_biUnion.mpr ⟨J,hJ,hi⟩⟩,a,b,c⟩

def starts (E : Row) := E.filter fun i => i=0 ∨ i-1 ∉ E

lemma components (hn : 0<n) (q e u : ℕ) (S : Finset Row) :
    #(starts (exceptions n q e u S)) ≤ u := by
  let A := starts (exceptions n q e u S)
  have step (i) (hi : i ∈ A) := exception_cover (mem_filter.mp hi).1
  choose! J mem sub fit int size using step
  have less (i) (hi : i ∈ A) (j) (hj : j ∈ A) (ij : i<j) : ∀ x ∈ J i, x < j := by
    obtain ⟨a,b,h⟩ := int i hi
    have z := mem i hi
    rw [h,mem_Ico] at z
    intro x hx
    rw [h,mem_Ico] at hx
    by_contra! le
    have : j-1 ∈ J i := by rw [h,mem_Ico];omega
    exact ((mem_filter.mp hj).2.resolve_left (by omega)) (sub _ hi this)
  have dis : (A:Set ℕ).PairwiseDisjoint J := by
    have r (i) (hi : i ∈ A) (j) (hj : j ∈ A) (ij : i<j) : Disjoint (J i) (J j) := by
      apply disjoint_left.mpr
      intro x hx hy
      have := less i hi j hj ij x hx
      obtain ⟨a,b,h⟩ := int j hj
      have z := mem j hj
      rw [h,mem_Ico] at z hy
      have : j-1 ∈ J j := by rw [h,mem_Ico];omega
      exact ((mem_filter.mp hj).2.resolve_left (by omega)) (sub _ hj this)
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with g|g
    · exact r i hi j hj g
    exact (r j hj i hi g).symm
  have z := sum_le_sum size
  rw [sum_const,smul_eq_mul,← mul_sum,← card_biUnion dis] at z
  have t := card_le_card (show A.biUnion J ⊆ range n by
    intro x hx
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp hx
    exact fit _ hi m)
  rw [card_range] at t
  exact Nat.le_of_mul_le_mul_right (z.trans (Nat.mul_le_mul_left _ t)) hn
end CycleLengths.Mesh
