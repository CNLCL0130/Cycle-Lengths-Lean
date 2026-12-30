import CycleLengths.Translate
namespace CycleLengths.Shorten
open Finset Mesh Raise
variable {S R W I : Row} {q δ d n u B k t : ℕ}

/-- Cumulative savings visit every interval of width δ before q. -/
def Steps (S : Row) (q δ : ℕ) := ∀ t<q, ∃ s ∈ S, s ≤ t ∧ t < s+δ

lemma Steps.base (δ : ℕ) : Steps {0} 0 δ := by simp [Steps]

lemma Steps.more (h : Steps S q δ) (l : k ≤ δ) :
    Steps (insert q S) (q+k) δ := by
  intro t ht
  by_cases b : t<q
  · obtain ⟨s,hs,u,v⟩ := h _ b
    exact ⟨s,mem_insert_of_mem hs,u,v⟩
  exact ⟨q,mem_insert_self _ _,by omega,by omega⟩

def widthLoss (R : Row) (t : ℕ) := #(slide t R \ R)
def Smooth (R : Row) (d δ : ℕ) :=
  R.Nonempty ∧ ∀ j ≤ δ, d*widthLoss R (2*j) ≤ #R

def good (R : Row) (t : ℕ) := R.filter (fun x => t+x ∈ R)

lemma good_count (R : Row) (t : ℕ) : #(good R t)+widthLoss R t=#R := by
  have e : slide t (good R t)=slide t R ∩ R := by
    ext x
    rw [slide_iff,good,mem_filter,mem_inter,slide_iff]
    by_cases l : t ≤ x
    · rw [Nat.add_sub_of_le l];tauto
    tauto
  have c := card_sdiff_add_card_inter (slide t R) R
  rw [← e,slide_size,slide_size,add_comm] at c
  exact c

lemma Smooth.count (a : Smooth R d δ) (j) (l : j ≤ δ) :
    (d-1)*#R ≤ d*#(good R (2*j)) := by
  have pos := card_pos.mpr a.1
  by_cases p : d=0
  · simp [p]
  have w := a.2 _ l
  have t := congrArg (d*·) (good_count R (2*j))
  dsimp at t
  rw [Nat.mul_add] at t
  rw [Nat.sub_mul,Nat.one_mul]
  omega

/-- For the even target 2i choose a previous stopping time. The resulting offset
is either 2i or 2i-1. -/
lemma Steps.round (w : Steps S q δ) (lim : 2*t<q) :
    ∃ j ≤ δ, ∃ s ∈ S, s+2*j ≤ 2*t ∧ 2*t ≤ s+2*j+1 := by
  obtain ⟨s,hs,l,r⟩ := w _ lim
  exact ⟨(2*t-s)/2,by omega,s,hs,by omega,by omega⟩

lemma average {A : ℕ → Row} {o : ℕ → ℕ}
    (size : ∀ i ∈ I, (d-1)*#R ≤ d*#(A i)) (pos : R.Nonempty)
    (choose : ∀ i ∈ I, ∀ x ∈ A i, x ∈ R ∧ o i+x ∈ W)
    (inj : Set.InjOn o ↑I) :
    #I*(d-1) ≤ d*#W := by
  let F := fun i => ({i}:Row) ×ˢ A i
  have mem (i) {x} (hx : x ∈ F i) : x.1=i ∧ x.2 ∈ A i := by
    exact ⟨mem_singleton.mp (mem_product.mp hx).1,(mem_product.mp hx).2⟩
  have dis : (I : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ h g => ne ((mem i h).1.symm.trans (mem j g).1)
  have bound : #(I.biUnion F) ≤ #(W ×ˢ R) := by
    apply card_le_card_of_injOn (fun x => (o x.1+x.2,x.2))
    · intro x hx
      obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
      obtain ⟨e,m⟩ := mem _ h
      rw [e]
      exact mem_product.mpr (choose i hi _ m).symm
    intro x hx y hy e
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,g⟩ := mem_biUnion.mp hy
    have a := (mem i h).1
    have b := (mem j g).1
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (inj (a.symm ▸ hi) (b.symm ▸ hj) (by omega)) e.2
  rw [card_biUnion dis,card_product] at bound
  simp only [F,card_product,card_singleton,one_mul] at bound
  have w := sum_le_sum size
  rw [sum_const,smul_eq_mul,← mul_sum] at w
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr pos)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact w.trans (Nat.mul_le_mul_left _ bound)
end CycleLengths.Shorten
