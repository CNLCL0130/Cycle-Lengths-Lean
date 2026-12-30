import CycleLengths.Cells
namespace CycleLengths.Mesh
open Finset

lemma padded {J : Row} (int : Interval J) :
    ∃ T : Row, #T ≤ 3 * #J ∧ ∀ I, Interval I → #I ≤ #J → ¬Disjoint J I → I ⊆ T := by
  obtain ⟨a,b,rfl⟩ := int
  refine ⟨Ico (a-(b-a)) (b+(b-a)),by rw [Nat.card_Ico,Nat.card_Ico];omega,?_⟩
  rintro I ⟨c,d,rfl⟩ size touch
  rw [Nat.card_Ico,Nat.card_Ico] at size
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp touch
  rw [mem_Ico] at hi hj
  intro k hk
  rw [mem_Ico] at hk ⊢
  omega

lemma covering (D : Finset Row) (F : ℕ → ℚ) (nonneg : ∀ i, 0 ≤ F i)
    (h : ∀ J ∈ D, J.Nonempty ∧ Interval J ∧ (#J:ℚ) ≤ ∑ i ∈ J, F i) :
    (#(D.biUnion id):ℚ) ≤ 3 * ∑ i ∈ D.biUnion id, F i := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hd : D.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp hd]
    obtain ⟨J,hj,big⟩ := exists_max_image D card hd
    obtain ⟨ne,int,w⟩ := h J hj
    obtain ⟨T,sz,hold⟩ := padded int
    let E := D.filter (Disjoint J)
    have s : E ⊆ D := filter_subset _ _
    have lt : E ⊂ D := by
      refine (ssubset_iff_of_subset s).mpr ⟨J,hj,?_⟩
      intro u
      obtain ⟨x,hx⟩ := ne
      exact disjoint_left.mp (mem_filter.mp u).2 hx hx
    have lower := ih E lt (fun I hi => h I (s hi))
    have sub : D.biUnion id ⊆ T ∪ E.biUnion id := by
      intro x hx
      obtain ⟨I,hi,xm⟩ := mem_biUnion.mp hx
      by_cases b : Disjoint J I
      · exact mem_union_right _ (mem_biUnion.mpr ⟨I,mem_filter.mpr ⟨hi,b⟩,xm⟩)
      exact mem_union_left _ (hold I (h I hi).2.1 (big I hi) b xm)
    have le : (#(D.biUnion id):ℚ) ≤ 3 * (#J:ℚ) + #(E.biUnion id) := by
      exact_mod_cast ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right sz _)
    have dis : Disjoint J (E.biUnion id) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨I,hi,xm⟩ := mem_biUnion.mp hy
      exact disjoint_left.mp (mem_filter.mp hi).2 hx xm
    have add : (∑ i ∈ J, F i) + (∑ i ∈ E.biUnion id, F i) ≤ ∑ i ∈ D.biUnion id, F i := by
      rw [← sum_union dis]
      exact sum_le_sum_of_subset_of_nonneg (union_subset
        (fun _ hx => mem_biUnion.mpr ⟨J,hj,hx⟩) (biUnion_subset_biUnion_of_subset_left _ s))
        (fun i _ _ => nonneg i)
    linarith

noncomputable def witnesses (N q e u : ℕ) (X : Row) : Finset Row := by
  classical
  exact (range N).powerset.filter (Bad N q e u X)

noncomputable def exceptional (N q e u : ℕ) (X : Row) := (witnesses N q e u X).biUnion id
noncomputable def exceptions (N q e u : ℕ) (S : Finset Row) := S.biUnion (exceptional N q e u)
def E (N q : ℕ) (S : Finset Row) := ∑ X ∈ S, energy N (label N q) X

variable {N q e u b : ℕ}

lemma individual (hn : 0<N) (hu : 0<u) (hb : 0<b) (hq : 0<q)
    (hr : 4*e*u ≤ q*b) (X : Row) :
    (#(exceptional N q e u X):ℚ) ≤ 12*(e:ℚ)^2 *
      (energy N (label N (q*b)) X - energy N (label N q) X) := by
  classical
  let D := witnesses N q e u X
  let f := fun i => (avg N (label N (q*b)) X i - avg N (label N q) X i)^2
  let F := fun i => 4*(e:ℚ)^2*f i
  have good : ∀ i, 0 ≤ F i := by
    intro i;unfold F f;exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  have bad (J : Row) (h : J ∈ D) : Bad N q e u X J := (mem_filter.mp h).2
  have bound : (#(D.biUnion id):ℚ) ≤ 3 * ∑ i ∈ D.biUnion id, F i := by
    apply covering D F good
    intro J h
    have z := bad J h
    refine ⟨?_,z.2.1,?_⟩
    · by_contra! t
      have hh := z.2.2.1
      rw [not_nonempty_iff_eq_empty.mp t,card_empty,Nat.mul_zero] at hh
      omega
    unfold F
    rw [← mul_sum]
    exact local_step hn hu hr (Nat.mul_pos hq hb) z
  have sub : D.biUnion id ⊆ range N := by
    intro i hi
    obtain ⟨J,hj,hm⟩ := mem_biUnion.mp hi
    exact (bad J hj).1 hm
  have a := sum_le_sum_of_subset_of_nonneg (f := F) sub (fun i _ _ => good i)
  rw [energy_step (nested N q b hb)]
  apply bound.trans
  apply le_trans (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℚ)≤3))
  unfold F f
  rw [← mul_sum]
  exact le_of_eq (by ring)

lemma total_step (hn : 0<N) (hu : 0<u) (hb : 0<b) (hq : 0<q)
    (hr : 4*e*u ≤ q*b) (S : Finset Row) :
    (#(exceptions N q e u S):ℚ) ≤ 12*(e:ℚ)^2 * (E N (q*b) S - E N q S) := by
  have le : (#(exceptions N q e u S):ℚ) ≤ ∑ X ∈ S, (#(exceptional N q e u X):ℚ) := by
    exact_mod_cast (card_biUnion_le (s := S) (t := exceptional N q e u))
  unfold E
  rw [← sum_sub_distrib,mul_sum]
  exact le.trans (sum_le_sum (fun X _ => individual hn hu hb hq hr X))

lemma total_bounds (S : Finset Row) (N q : ℕ) : 0 ≤ E N q S ∧ E N q S ≤ (#S:ℚ) * N := by
  refine ⟨sum_nonneg (fun X _ => (energy_bounds N (label N q) X).1),?_⟩
  simpa [E,nsmul_eq_mul] using sum_le_card_nsmul S (energy N (label N q)) (N:ℚ)
    (fun X _ => (energy_bounds N (label N q) X).2)
end CycleLengths.Mesh
