import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-! Lemma 3.1 on a line. Positions are integers starting at 0.
An arc i covers [l i, r i] and uses [l i, r i) as edge indices. -/
namespace CycleLengths
open Finset
variable {ι : Type*} [DecidableEq ι]

def Pack (l r : ι → ℕ) (A : Finset ι) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r i ≤ l j ∨ r j ≤ l i

def inside (l r : ι → ℕ) (i : ι) := Ioo (l i) (r i)
def closedArc (l r : ι → ℕ) (i : ι) := Icc (l i) (r i)
def units (w : ι → ℕ) (A : Finset ι) := A.filter fun i => w i = 1
def Fork (l w : ι → ℕ) (A : Finset ι) :=
  ∃ i ∈ A, ∃ j ∈ A, w i = 1 ∧ w j = 1 ∧ l j = l i + 2

variable {l r w : ι → ℕ} {S T : Finset ι}

lemma Pack.left (h : Pack l r T) {a : ι} (ha : ∀ j ∈ T, r a ≤ l j) :
    Pack l r (insert a T) := by
  intro i hi j hj hij
  rcases mem_insert.mp hi with rfl|hi₁
  · exact Or.inl (ha j ((mem_insert.mp hj).resolve_left (Ne.symm hij)))
  rcases mem_insert.mp hj with rfl|hj
  · exact Or.inr (ha i hi₁)
  exact h i hi₁ j hj hij

lemma Pack.glue {U : Finset ι} (h : Pack l r S) (g : Pack l r U)
    (hc : ∀ i ∈ S, ∀ j ∈ U, r i ≤ l j) : Pack l r (S ∪ U) := by
  intro i hi j hj hn
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact h i hi j hj hn
  · exact Or.inl (hc _ hi _ hj)
  · exact Or.inr (hc _ hj _ hi)
  · exact g i hi j hj hn

omit [DecidableEq ι] in
lemma Fork.more {U : Finset ι} (h : Fork l w S) (s : S ⊆ U) : Fork l w U := by
  obtain ⟨i,hi,j,hj,hh⟩ := h
  exact ⟨i,s hi,j,s hj,hh⟩

omit [DecidableEq ι] in
lemma union_bound {α : Type*} [DecidableEq α] (f : ι → Finset α)
    {A B C : Finset ι} (h : ∀ i ∈ A, i ∈ B ∨ i ∈ C) :
    #(A.biUnion f) ≤ #(B.biUnion f) + #(C.biUnion f) := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  exact mem_union.mpr ((h i hi).imp (fun t => mem_biUnion.mpr ⟨i,t,hx⟩)
    (fun t => mem_biUnion.mpr ⟨i,t,hx⟩))

/-- Two colours cover every interior vertex. Among intervals meeting the first arc
only an interval with furthest right end needs to be kept for the recursive call. -/
theorem two_cover (S : Finset ι) (l r : ι → ℕ) (h : ∀ i ∈ S, l i < r i) :
    ∃ A ⊆ S, ∃ B ⊆ S, Pack l r A ∧ Pack l r B ∧
      S.biUnion (inside l r) ⊆ A.biUnion (inside l r) ∪ B.biUnion (inside l r) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨∅,by simp,∅,by simp,by simp [Pack],by simp [Pack],by simp⟩
    obtain ⟨a,ha,hmin⟩ := exists_min_image S l hn
    let E := S.filter fun i => l i < r a
    obtain ⟨b,hb,hmax⟩ := exists_max_image E r ⟨a,mem_filter.mpr ⟨ha,h a ha⟩⟩
    let T := S.filter fun i => i ≠ a ∧ (i = b ∨ r a ≤ l i)
    have ts : T ⊆ S := filter_subset _ _
    have an : a ∉ T := by simp [T]
    obtain ⟨A,hA,B,hB,pA,pB,u⟩ := ih T
      ((ssubset_iff_of_subset ts).2 ⟨a,ha,an⟩) (fun i hi => h i (ts hi))
    have cov : S.biUnion (inside l r) ⊆ inside l r a ∪
        (A.biUnion (inside l r) ∪ B.biUnion (inside l r)) := by
      intro x hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      obtain ⟨hl,hr⟩ := mem_Ioo.mp hx
      have ll := hmin i hi
      apply mem_union.mpr
      by_cases ha' : x < r a
      · exact .inl (mem_Ioo.mpr ⟨by omega,ha'⟩)
      apply Or.inr
      apply u
      apply mem_biUnion.mpr
      by_cases he : l i < r a
      · have ir := hmax i (mem_filter.mpr ⟨hi,he⟩)
        have hh := mem_filter.mp hb
        have ba : b ≠ a := by intro e; rw [e] at ir; omega
        exact ⟨b,mem_filter.mpr ⟨hh.1,ba,.inl rfl⟩,mem_Ioo.mpr ⟨by omega,by omega⟩⟩
      exact ⟨i,mem_filter.mpr ⟨hi,by intro e; rw [e] at he; exact he (h a ha),
        .inr (by omega)⟩,hx⟩
    have step {C D : Finset ι} (c : C ⊆ T) (d : D ⊆ T) (pc : Pack l r C)
        (pd : Pack l r D) (hbc : b ∉ C) :
        insert a C ⊆ S ∧ D ⊆ S ∧ Pack l r (insert a C) ∧ Pack l r D := by
      refine ⟨insert_subset ha (Subset.trans c ts),Subset.trans d ts,pc.left ?_,pd⟩
      intro j hj
      exact (mem_filter.mp (c hj)).2.2.resolve_left (by rintro rfl; contradiction)
    by_cases hba : b ∈ A
    · by_cases hbb : b ∈ B
      · let C := A.erase b
        have sc : C ⊆ T := Subset.trans (erase_subset _ _) hA
        have pc : Pack l r C := fun i hi j hj => pA i (mem_erase.mp hi).2 j (mem_erase.mp hj).2
        obtain ⟨s,t,p,q⟩ := step sc hB pc pB (by simp [C])
        refine ⟨_,s,_,t,p,q,?_⟩
        rw [biUnion_insert,union_assoc]
        intro x hx
        rcases mem_union.mp (cov hx) with h|h
        · exact mem_union_left _ h
        apply mem_union_right
        rcases mem_union.mp h with h|h
        · obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h
          by_cases e : i = b
          · exact mem_union_right _ (mem_biUnion.mpr ⟨i,e.symm ▸ hbb,hx⟩)
          exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨e,hi⟩,hx⟩)
        exact mem_union_right _ h
      obtain ⟨s,t,p,q⟩ := step hB hA pB pA hbb
      refine ⟨_,s,_,t,p,q,?_⟩
      rw [biUnion_insert,union_assoc,union_comm (B.biUnion _)]
      exact cov
    obtain ⟨s,t,p,q⟩ := step hA hB pA pB hba
    refine ⟨_,s,_,t,p,q,?_⟩
    rwa [biUnion_insert,union_assoc]

lemma interior_bound (S : Finset ι) (l r w : ι → ℕ)
    (hw : ∀ i ∈ S, r i = l i + 2*w i + 1) :
    ∃ A ⊆ S, Pack l r A ∧ #(S.biUnion (inside l r)) ≤ 4 * ∑ i ∈ A, w i := by
  obtain ⟨A,sa,B,sb,pa,pb,h⟩ := two_cover S l r fun i hi => by have := hw i hi; omega
  have aux (T : Finset ι) (s : T ⊆ S) :
      #(T.biUnion (inside l r)) ≤ 2 * ∑ i ∈ T, w i := by
    rw [mul_sum]
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i hi
    rw [inside,Nat.card_Ioo,hw i (s hi)]
    omega
  have u := (card_le_card h).trans (card_union_le _ _)
  have a := aux A sa
  have b := aux B sb
  by_cases e : ∑ i ∈ B, w i ≤ ∑ i ∈ A, w i
  · exact ⟨A,sa,pa,by omega⟩
  exact ⟨B,sb,pb,by omega⟩
end CycleLengths
