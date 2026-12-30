import CycleLengths.Bands
namespace CycleLengths.Segment
open Finset Mesh Raise
variable {T G : Finset Row} {J H F : Row} {A : ℕ → ℕ} {N l : ℕ}

def leftEnd (J : Row) := if h : J.Nonempty then J.min' h else 0

lemma cell_repr (int : Interval J) : J = Ico (leftEnd J) (leftEnd J+#J) := by
  by_cases h : J.Nonempty
  · obtain ⟨a,e⟩ := repr_cell int (card_pos.mpr h)
    have v : a ∈ J := by
      have := card_pos.mpr h
      exact (show Ico a (a+#J) ⊆ J from e.ge) (mem_Ico.mpr (by omega))
    have b := min'_le J a v
    have c := (mem_Ico.mp ((show J ⊆ Ico a (a+#J) from e.le) (J.min'_mem h))).1
    rwa [leftEnd,dif_pos h,le_antisymm b c]
  simp [not_nonempty_iff_eq_empty.mp h]

lemma before (h : Interval H) (g : Interval J) (d : Disjoint H J)
    (p : 0<#H) (q : 0<#J) : leftEnd H+#H ≤ leftEnd J ∨ leftEnd J+#J ≤ leftEnd H := by
  by_contra! z
  have hh : max (leftEnd J) (leftEnd H) ∈ H :=
    (show Ico (leftEnd H) (leftEnd H+#H) ⊆ H from (cell_repr h).ge)
      (mem_Ico.mpr (by omega))
  have jj : max (leftEnd J) (leftEnd H) ∈ J :=
    (show Ico (leftEnd J) (leftEnd J+#J) ⊆ J from (cell_repr g).ge)
      (mem_Ico.mpr (by omega))
  exact disjoint_left.mp d hh jj

lemma sum_inc (A : ℕ → ℕ) (mono : Monotone A) (l N : ℕ) :
    ∑ i ∈ Ico l (l+N), (A (i+1)-A i) = A (l+N) - A l := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← Nat.add_assoc,sum_Ico_succ_top (by omega),ih]
    have := mono (show l ≤ l+N by omega)
    have := mono (show l+N ≤ l+N+1 by omega)
    omega

lemma debit_sum (mono : Monotone A) (t : Tiling T (range N)) (sub : G ⊆ T) (h B : ℕ) :
    ∑ J ∈ G, debit A h B (leftEnd J) #J ≤ 2*h+B := by
  let f (i : ℕ) := min (A i) (2*h+B)
  have m : Monotone f := fun _ _ l => min_le_min (mono l) le_rfl
  have eq (J) (hj : J ∈ T) :
      debit A h B (leftEnd J) #J = ∑ i ∈ J, (f (i+1)-f i) := by
    conv_rhs => rw [cell_repr (t.int J hj),sum_inc f m]
    rfl
  apply (sum_le_sum_of_subset sub).trans
  rw [sum_congr rfl eq,t.sum (fun i => f (i+1)-f i),sum_range_tsub m N]
  unfold f
  omega

lemma pieces_sum (t : Tiling T H) (F : Row) : ∑ J ∈ T, #(J ∩ F) = #(H ∩ F) := by
  have d : (T:Set Row).PairwiseDisjoint (fun J => J ∩ F) :=
    fun _ hx _ hy h => (t.dis hx hy h).mono inter_subset_left inter_subset_left
  rw [← card_biUnion d]
  congr 1
  rw [← t.union]
  ext x
  simp only [mem_biUnion,mem_inter,id_eq]
  aesop

lemma family_sum_le (t : Tiling T (range N)) (sub : G ⊆ T) : ∑ J ∈ G, #J ≤ N :=
  (sum_le_sum_of_subset sub).trans (t.total.trans (card_range _)).le

lemma occupied_size {h : ℕ} (t : Tiling T (range N)) (bound : ∀ J ∈ T, #J ≤ h) (C : Row)
    (hits : ∀ J ∈ G, J ∈ T ∧ (J ∩ C).Nonempty) :
    ∑ J ∈ G, #J ≤ #C*h := by
  have sub : G ⊆ T := fun _ hx => (hits _ hx).1
  have l : #G ≤ #C := by
    have a : (∑ _ ∈ G, 1) ≤ ∑ J ∈ G, #(J ∩ C) :=
      sum_le_sum (fun J hj => card_pos.mpr (hits J hj).2)
    simpa using a.trans ((sum_le_sum_of_subset sub).trans (Raise.TilingCost t C))
  have q := sum_le_card_nsmul G Finset.card h (fun _ g => bound _ (sub g))
  rw [smul_eq_mul] at q
  exact q.trans (Nat.mul_le_mul_right _ l)
end CycleLengths.Segment
