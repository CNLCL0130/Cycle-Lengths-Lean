import CycleLengths.Diameter
namespace CycleLengths.Raise
open Mesh Finset
variable {M L : ℕ} {X H J : Row} {β : ℚ} {R : Finset (ZMod M)}

def keep (R : Finset (ZMod M)) (X : Row) :=
  X.filter fun x : ℕ => (x:ZMod M) ∈ R

def active (M : ℕ) [NeZero M] (β : ℚ) (X H : Row) :=
  univ.filter fun r : ZMod M => 2*(β/M) ≤ mean (lane r X) H

lemma keep_sum [NeZero M] (R : Finset (ZMod M)) (X H : Row) :
    mean (keep R X) H = ∑ r ∈ R, mean (lane r X) H := by
  rw [← sum_lanes M (keep R X) H]
  conv_rhs => rw [← univ_inter R,← filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro r _
  split
  next h =>
    have e : lane r (keep R X) = lane r X := by
      ext x
      simp only [keep,lane,mem_filter]
      exact ⟨fun g => ⟨g.1.1,g.2⟩,fun g => ⟨⟨g.1,g.2.symm ▸ h⟩,g.2⟩⟩
    rw [e]
  next h =>
    have e : lane r (keep R X) = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨x,hx⟩
      obtain ⟨u,v⟩ := mem_filter.mp hx
      exact h (v ▸ (mem_filter.mp u).2)
    rw [e]
    simp [mean_eq]

lemma retain_mass [NeZero M] (mp : 0<M) (be : 0≤β) (X H : Row) :
    mean X H-2*β ≤ mean (keep (active M β X H) X) H := by
  let R := active M β X H
  rw [keep_sum,← sum_lanes M X H,← sum_sdiff (subset_univ R)]
  have le := sum_le_card_nsmul (univ \ R) (fun r => mean (lane r X) H) (2*(β/M))
    (by intro r hr;by_contra! h;exact (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨mem_univ _,h.le⟩))
  rw [nsmul_eq_mul] at le
  have cp : (0:ℚ)<M := Nat.cast_pos.mpr mp
  have h : (#(univ \ R):ℚ) ≤ M := Nat.cast_le.mpr ((card_le_univ _).trans (ZMod.card _).le)
  have e := le.trans (mul_le_mul_of_nonneg_right h (mul_nonneg (by norm_num) (div_nonneg be cp.le)))
  rw [mul_left_comm,mul_div_cancel₀ _ cp.ne'] at e
  change _ ≤ ∑ r ∈ R, _
  linarith

def Clean (M L : ℕ) (β : ℚ) (X H : Row) :=
  ∀ r : ZMod M, Regular (lane r X) H (β/M) L

lemma Clean.regular [NeZero M] (c : Clean M L β X H) (mp : 0<M) (be : 0≤β)
    (R : Finset (ZMod M)) : Regular (keep R X) H β L := by
  intro J sub int big
  have cp : (0:ℚ)<M := Nat.cast_pos.mpr mp
  rw [keep_sum,keep_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul R _ (β/M) (fun r _ => c r J sub int big)).trans
  rw [nsmul_eq_mul]
  have h : (#R:ℚ) ≤ M := Nat.cast_le.mpr ((card_le_univ _).trans (ZMod.card _).le)
  exact (mul_le_mul_of_nonneg_right h (div_nonneg be cp.le)).trans (mul_div_cancel₀ _ cp.ne').le

lemma Clean.all [NeZero M] (c : Clean M L β X H) (mp : 0<M) (be : 0≤β) :
    Regular X H β L := by
  have h := c.regular mp be univ
  simpa [keep] using h

lemma Clean.hit [NeZero M] (c : Clean M L β X H) (mp : 0<M) (be : 0<β)
    (sub : J ⊆ H) (int : Interval J) (big : #H ≤ L*#J) :
    active M β X H ⊆ residues M (J ∩ keep (active M β X H) X) := by
  intro r hr
  have v : 2*(β/M) ≤ mean (lane r X) H := (mem_filter.mp hr).2
  have l := (abs_le.mp (c r J sub int big)).1
  have p : 0 < mean (lane r X) J := by linarith [div_pos be (Nat.cast_pos.mpr mp)]
  have ne : (J ∩ lane r X).Nonempty := by
    by_contra! e
    rw [mean_eq,not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero,zero_div] at p
    exact lt_irrefl _ p
  obtain ⟨x,hx⟩ := ne
  obtain ⟨xj,t⟩ := mem_inter.mp hx
  obtain ⟨xx,xr⟩ := mem_filter.mp t
  exact mem_image.mpr ⟨x,mem_inter.mpr ⟨xj,mem_filter.mpr ⟨xx,xr.symm ▸ hr⟩⟩,xr⟩

lemma enough [NeZero M] (mp : 0<M) (int : Interval H) (large : (M:ℚ) ≤ β*#H)
    (R : Finset (ZMod M)) (X : Row) : (mean (keep R X) H-β)*M ≤ (#R:ℚ) := by
  have cp : (0:ℚ)<M := Nat.cast_pos.mpr mp
  have h : (#R:ℚ) ≤ M := Nat.cast_le.mpr ((card_le_univ _).trans (ZMod.card _).le)
  have pos : (0:ℚ)<#H := by
    by_contra! neg
    have z := le_antisymm neg (Nat.cast_nonneg _)
    rw [z,mul_zero] at large
    linarith
  have u (r : ZMod M) (_ : r ∈ R) :
      mean (lane r X) H * #H ≤ (#H:ℚ)/M+1 := by
    rw [card_mean]
    apply le_trans _ (class_error r mp int)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).2⟩
  have v := sum_le_card_nsmul R _ _ u
  rw [nsmul_eq_mul,mul_add,mul_one,← sum_mul,← keep_sum] at v
  have l : (mean (keep R X) H-β)*#H ≤ (#R:ℚ)*(#H/M) := by linarith
  rw [← mul_div_assoc,le_div_iff₀ cp,mul_right_comm] at l
  exact le_of_mul_le_mul_right l pos
end CycleLengths.Raise
