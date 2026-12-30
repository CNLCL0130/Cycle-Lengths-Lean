import CycleLengths.LadderBounds
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι κ : Type*} {S A B : Finset ι} {n d u p q : ℕ} {X Y : ι → ℕ}
  {C D M : Row}

lemma sdiff_chain [DecidableEq ι] (s : A ⊆ S) (t : B ⊆ A) :
    #(S \ B)=#(S \ A)+#(A \ B) := by
  have := card_sdiff_add_card_eq_card s
  have := card_sdiff_add_card_eq_card t
  have := card_sdiff_add_card_eq_card (Subset.trans t s)
  omega

lemma remove_cost [DecidableEq ι] (S A : Finset ι) : #(S \ (S \ A)) ≤ #A := by
  apply card_le_card
  intro i hi;simp only [mem_sdiff] at hi;tauto

def denseAt [DecidableEq κ] (S : Finset ι) (g : ι → κ) (b n : ℕ) (i : ι) :=
  n ≤ b*#(cluster S g i)

theorem dense_filter [DecidableEq ι] [DecidableEq κ] (S : Finset ι)
    (g : ι → κ) (n d u : ℕ) (t : #(S.image g) ≤ u) (p : 0<u) :
    ∃ A ⊆ S, d*#(S \ A) ≤ n ∧ ∀ i ∈ A, denseAt A g (u*d) n i := by
  classical
  let A := S.filter (denseAt S g (u*d) n)
  have s : A ⊆ S := filter_subset _ _
  refine ⟨A,s,?_,?_⟩
  · let K := (S \ A).image g
    have up : #K ≤ u := (card_le_card (image_subset_image sdiff_subset)).trans t
    have v (c) (hc : c ∈ K) : (u*d)*#(part (S \ A) g c) ≤ n := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      obtain ⟨j,l⟩ := mem_sdiff.mp hi
      have miss : ¬denseAt S g (u*d) n i := fun x => l (mem_filter.mpr ⟨j,x⟩)
      have sub : part (S \ A) g (g i) ⊆ cluster S g i := fun _ h =>
        mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
      exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (le_of_not_ge miss)
    have w := sum_le_sum v
    have eq : #(S \ A) = ∑ c ∈ K, #(part (S \ A) g c) :=
      card_eq_sum_card_fiberwise (f:=g) (fun _ hi => mem_image_of_mem _ hi)
    rw [← mul_sum,← eq,sum_const,smul_eq_mul,Nat.mul_assoc] at w
    exact Nat.le_of_mul_le_mul_left (w.trans (Nat.mul_le_mul_right n up)) p
  intro i hi
  obtain ⟨m,h⟩ := mem_filter.mp hi
  have sub : cluster S g i ⊆ cluster A g i := by
    intro j hj
    obtain ⟨a,b⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,by simpa only [denseAt,cluster,b] using h⟩,b⟩
  exact h.trans (Nat.mul_le_mul_left _ (card_le_card sub))

lemma rich_fiber [DecidableEq κ] (S : Finset ι) (g : ι → κ) (m : S.Nonempty) :
    ∃ i ∈ S, #S ≤ #(S.image g)*#(cluster S g i) := by
  obtain ⟨i,hi,h⟩ := exists_max_image S (fun i => #(cluster S g i)) m
  refine ⟨i,hi,?_⟩
  rw [Nat.mul_comm]
  refine card_le_mul_card_image_of_maps_to (fun i hi => mem_image_of_mem g hi) _ ?_
  intro c hc
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  exact h _ hj

lemma same_span {x y : ℕ} (a : x<n) (b : y<n) (h : 0<p)
    (e : level (ticks n p) x=level (ticks n p) y) : p*(y-x) ≤ n := by
  have g := narrow h n _ a _ b e
  have := Nat.zero_le ((n-1)/p)
  have w : y-x ≤ (n-1)/p := by omega
  exact (Nat.mul_le_mul_left _ w).trans ((Nat.mul_div_le _ _).trans (Nat.sub_le _ _))

def withinBlock (X Y : ι → ℕ) (D : Row) (i : ι) := level D (X i)=level D (Y i)

lemma long_short [DecidableEq ι] (m : Matching S X Y n) (p0 : 0<p)
    (le : ∀ i ∈ S, X i ≤ Y i) (q : ℕ) :
    ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧
      #(S \ (A ∪ B)) ≤ #(linkBand n p q S (fun i => Y i-X i)) ∧
      (∀ i ∈ A, level (ticks n p) (X i)<level (ticks n p) (Y i)) ∧
      (∀ i ∈ B, q*(Y i-X i)<n) := by
  classical
  let A := S.filter fun i => level (ticks n p) (X i)<level (ticks n p) (Y i)
  let B := (S \ A).filter fun i => q*(Y i-X i)<n
  have t : B ⊆ S \ A := filter_subset _ _
  refine ⟨A,filter_subset _ _,B,Subset.trans t sdiff_subset,
    disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp (t hj)).2 hi),?_,
    fun _ hi => (mem_filter.mp hi).2,fun _ hi => (mem_filter.mp hi).2⟩
  apply card_le_card
  intro i hi
  obtain ⟨g,l⟩ := mem_sdiff.mp hi
  rw [mem_union,not_or] at l
  have e := le_antisymm (level_mono (ticks n p) (le _ g)) (le_of_not_gt fun v => l.1 (mem_filter.mpr ⟨g,v⟩))
  have s := m.fit _ g
  exact mem_filter.mpr ⟨g,le_of_not_gt (fun z => l.2 (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨g,l.1⟩,z⟩)),same_span s.1 s.2 p0 e⟩
end CycleLengths.Shorten
