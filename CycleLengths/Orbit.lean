import CycleLengths.LaneStep

namespace CycleLengths.Raise
open Mesh Finset
variable {X Y H : Row} {d : ℕ} {β b : ℚ}

lemma mean_mono (H : Row) (sub : X ⊆ Y) : mean X H ≤ mean Y H := by
  rw [mean_eq,mean_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (inter_subset_inter
    (Subset.refl _) sub))) (Nat.cast_nonneg _)

lemma sum_lanes (d : ℕ) [NeZero d] (X H : Row) :
    ∑ r : ZMod d, mean (lane r X) H = mean X H := by
  simp only [mean_eq,lane,inter_filter,div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
  rw [show ∑ r : ZMod d, #((H ∩ X).filter fun i : ℕ => (i:ZMod d)=r) = #(H ∩ X) from
    lane_sum d (H ∩ X)]

lemma gain (r : ZMod d) [NeZero d] (H : Row) (sub : X ⊆ Y) :
    mean (lane r Y) H - mean (lane r X) H ≤ mean Y H - mean X H := by
  have f (a : ZMod d) (_ : a ∈ univ) :
      0 ≤ mean (lane a Y) H - mean (lane a X) H :=
    sub_nonneg.mpr (mean_mono H (filter_subset_filter _ sub))
  have s := single_le_sum f (mem_univ r)
  rwa [sum_sub_distrib,sum_lanes,sum_lanes] at s

lemma parity_orbit [NeZero d] (F : Finset (ZMod d)) (ne : F.Nonempty)
    (closed : ∀ r ∈ F, r-2 ∈ F) :
    (∀ r ∈ F, r+2 ∈ F) ∧ ∃ j < 2, ∀ x : ℕ, x%2=j → (x:ZMod d) ∈ F := by
  have eq : F.image (·-2) = F := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr closed)
    exact (card_image_of_injOn (by intro a _ b _ e;exact sub_left_inj.mp e)).symm.le
  have back (r) (hr : r ∈ F) : r+2 ∈ F := by
    obtain ⟨x,hx,h⟩ := mem_image.mp (show r ∈ F.image (·-2) by rwa [eq])
    rwa [← h,sub_add_cancel]
  obtain ⟨r,hr⟩ := ne
  refine ⟨back,r.val%2,Nat.mod_lt _ (by decide),?_⟩
  have peel (a : ℕ) (ha : (a:ZMod d) ∈ F) : ((a%2:ℕ):ZMod d) ∈ F := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases e : a < 2
      · rwa [Nat.mod_eq_of_lt e]
      have g := closed _ ha
      rw [show a%2=(a-2)%2 by omega]
      apply ih (a-2) (by omega)
      rwa [Nat.cast_sub (by omega),Nat.cast_ofNat]
  have first := peel r.val (by rwa [ZMod.natCast_zmod_val])
  intro x hx
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x < 2
    · rw [← Nat.mod_eq_of_lt e,hx]
      exact first
    have u := back _ (ih (x-2) (by omega) (by omega))
    rwa [Nat.cast_sub (by omega),Nat.cast_ofNat,sub_add_cancel] at u

lemma dense_or_gain (p q : ZMod d → ℚ) [NeZero d] (be : 0 ≤ β)
    (large : 2*β*d ≤ ∑ r, p r) (bound : b ≤ 1/(d:ℚ)+β)
    (step : ∀ r, 2*β ≤ p r → min (1/(d:ℚ)) (p r+b) - 10*β ≤ q (r-2)) :
    (∃ r, b-13*β ≤ q r - p r) ∨
      ∃ j < 2, ∀ x : ℕ, x%2=j → 1/(d:ℚ)-10*β ≤ q x := by
  let F := univ.filter (fun r => 2*β ≤ p r)
  have mem (r) : r ∈ F ↔ 2*β ≤ p r := by simp [F]
  have ne : F.Nonempty := by
    have h : (∑ _ : ZMod d, 2*β) ≤ ∑ r, p r := by
      rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm]
      exact large
    obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty h
    exact ⟨x,(mem _).mpr hx⟩
  by_cases c : ∀ r ∈ F, r-2 ∈ F
  · obtain ⟨back,j,hj,orbit⟩ := parity_orbit F ne c
    obtain ⟨r,hr,hm⟩ := exists_min_image F p ne
    by_cases low : p r+b ≤ 1/(d:ℚ)
    · left
      refine ⟨r,?_⟩
      have h := step _ ((mem _).mp (back _ hr))
      rw [add_sub_cancel_right] at h
      have u : p r+b ≤ min (1/(d:ℚ)) (p (r+2)+b) :=
        le_min low (by linarith [hm _ (back _ hr)])
      linarith
    right
    refine ⟨j,hj,?_⟩
    intro x hx
    have hx' := back _ (orbit x hx)
    have u := step _ ((mem _).mp hx')
    rwa [add_sub_cancel_right,min_eq_left (by linarith [hm _ hx'])] at u
  push_neg at c
  obtain ⟨r,hr,hn⟩ := c
  left
  refine ⟨r-2,?_⟩
  rw [mem] at hr hn
  have h : b-β ≤ min (1/(d:ℚ)) (p r+b) := le_min (by linarith) (by linarith)
  linarith [step r hr]
end CycleLengths.Raise
