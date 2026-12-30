import CycleLengths.CellDegree
namespace CycleLengths.Example
open Finset SimpleGraph
variable {n a b i j k l x y z m s r p u : ℕ} {f h : ℕ → ℕ} {R : ℕ → ℕ → Prop}
  {G : SimpleGraph (Fin (n+1))} {C : RingOrder G l}

variable {D A B : Finset ℕ}

/-- The link after block i is contracted precisely for i ∈ A. The cut
between the last and first copies is chosen outside A. -/
def start (A : Finset ℕ) (i : ℕ) := 6*i-#(A ∩ range i)
def bases (A : Finset ℕ) (s : ℕ) := (range s).image (start A)

lemma base_eq (A i) : start A i+#(A ∩ range i)=6*i := by
  have b : #(A ∩ range i) ≤ i := (card_le_card inter_subset_right).trans_eq (card_range _)
  unfold start;omega

lemma base_zero (A) : start A 0=0 := by simp [start]

lemma base_step (A : Finset ℕ) (i) :
    start A (i+1)=start A i+(if i ∈ A then 5 else 6) := by
  have g := base_eq A i
  have e := base_eq A (i+1)
  by_cases u : i ∈ A
  · have a : A ∩ range (i+1)=insert i (A ∩ range i) := by
      ext x;rw [range_add_one];by_cases h : x=i <;> simp [h,u]
    rw [a,card_insert_of_not_mem (by simp)] at e
    rw [if_pos u];omega
  have a : A ∩ range (i+1)=A ∩ range i := by
    ext x;rw [range_add_one];by_cases h : x=i <;> simp [h,u]
  rw [a] at e
  rw [if_neg u];omega

lemma base_strict (A) : StrictMono (start A) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [base_step];split <;> omega

lemma base_gap (A) (h : i<j) : start A i+5 ≤ start A j := by
  have l := (base_strict A).monotone (show i+1 ≤ j from h)
  rw [base_step] at l
  split at l <;> omega

lemma bases_count (A s) : #(bases A s)=s := by
  rw [bases,card_image_of_injective _ (base_strict A).injective,card_range]

lemma bases_cells (sp : 0<s) (u : A ⊆ range (s-1)) (size : n+1+#A=6*s) :
    Cells (bases A s) n := by
  have e := base_eq A (s-1)
  rw [inter_eq_left.mpr u] at e
  have top : start A (s-1)+5=n := by omega
  have z : 0 ∈ bases A s := mem_image.mpr ⟨0,mem_range.mpr sp,base_zero A⟩
  refine ⟨z,?_,?_,?_⟩
  · intro x h
    obtain ⟨i,l,rfl⟩ := mem_image.mp h
    have := (base_strict A).monotone (by have := mem_range.mp l;omega : i ≤ s-1)
    omega
  · intro x a y b ne
    obtain ⟨i,h,rfl⟩ := mem_image.mp a
    obtain ⟨j,l,rfl⟩ := mem_image.mp b
    exact (lt_or_gt_of_ne (fun t => ne (congrArg (start A) t))).imp (base_gap A) (base_gap A)
  intro x h
  let B := (bases A s).filter (· ≤ x)
  obtain ⟨y,k,g⟩ := exists_max_image B id ⟨0,mem_filter.mpr ⟨z,Nat.zero_le x⟩⟩
  obtain ⟨b,c⟩ := mem_filter.mp k
  refine ⟨_,b,c,?_⟩
  obtain ⟨i,l,rfl⟩ := mem_image.mp b
  have := mem_range.mp l
  by_cases a : i=s-1
  · rw [a];omega
  have p := base_step A i
  by_contra! bad
  have t : start A (i+1) ≤ x := by split at p <;> omega
  have q : start A (i+1) ≤ start A i :=
    g _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr (by omega)),t⟩)
  exact (not_le_of_gt (base_strict A (Nat.lt_succ_self i))) q
end CycleLengths.Example
