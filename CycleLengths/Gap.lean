import CycleLengths.TwoSteps

namespace CycleLengths.Raise
open Finset Mesh
variable {M o t d : ℕ} {β b : ℚ} {T : Row}

lemma small_gap [NeZero M] (R : Finset (ZMod M)) (mp : 0<M) (bp : 0 < b-β)
    (big : (b-β)*M ≤ (#R:ℚ)) :
    ∃ r ∈ R, ∃ a : ℕ, 0<a ∧ (b-β)*a ≤ 1 ∧ r+(a:ZMod M) ∈ R := by
  have rp : 0 < #R := Nat.cast_pos.mp ((mul_pos bp (Nat.cast_pos.mpr mp)).trans_le big)
  let k := M/#R
  have short : (b-β)*k ≤ 1 := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr rp)
    rw [mul_assoc,one_mul,← Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_mul_le_self M #R)) bp.le).trans big
  by_contra! no
  let f := fun u : ZMod M × ℕ => u.1+(u.2 : ZMod M)
  have le : ∀ x ∈ R, ∀ y ∈ R, ∀ i ≤ k, ∀ j ≤ k, x+(i:ZMod M)=y+(j:ZMod M) → i≤j := by
    intro x hx y hy i hi j _ eq
    by_contra! gt
    apply no x hx (i-j) (by omega) ((mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (show i-j ≤ k by omega)) bp.le).trans short)
    rwa [Nat.cast_sub gt.le,← add_sub_assoc,eq,add_sub_cancel_right]
  have inj : Set.InjOn f ↑(R ×ˢ range (k+1)) := by
    rintro ⟨x,i⟩ h ⟨y,j⟩ g e
    obtain ⟨hx,hi⟩ := mem_product.mp h
    obtain ⟨hy,hj⟩ := mem_product.mp g
    have a : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have b' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
    have ij := le_antisymm (le x hx y hy i a j b' e) (le y hy x hx j b' i a e.symm)
    subst j
    have xy : x=y := add_right_cancel e
    rw [xy]
  have v := card_le_univ ((R ×ˢ range (k+1)).image f)
  rw [card_image_of_injOn inj,card_product,card_range,ZMod.card] at v
  exact (not_le.mpr (Nat.lt_mul_div_succ M rp)) v

def spanSet (T : Row) (o t : ℕ) := (Ico o (o+t) ∩ T).image (fun x => x-o) ∪ {t}

lemma span_card : #(spanSet T o t) = #(Ico o (o+t) ∩ T) + 1 := by
  have l (x) (h : x ∈ Ico o (o+t) ∩ T) := mem_Ico.mp (mem_inter.mp h).1
  unfold spanSet
  rw [card_union_of_disjoint,card_singleton,card_image_of_injOn]
  · intro x hx y hy e
    have := l x hx
    have := l y hy
    dsimp at e
    omega
  apply disjoint_singleton_right.mpr
  intro h
  obtain ⟨x,hx,e⟩ := mem_image.mp h
  have := l _ hx
  omega

lemma span_top : t ∈ spanSet T o t := mem_union_right _ (mem_singleton_self _)

lemma span_le {x : ℕ} (h : x ∈ spanSet T o t) : x ≤ t := by
  rcases mem_union.mp h with h|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have := mem_Ico.mp (mem_inter.mp hx).1
    omega
  exact (mem_singleton.mp h).le

lemma span_zero (p : 0<t) (lo : o ∈ T) : 0 ∈ spanSet T o t :=
  mem_union_left _ (mem_image.mpr ⟨o,mem_inter.mpr ⟨mem_Ico.mpr (by omega),lo⟩,Nat.sub_self _⟩)

lemma span_mem (hi : o+t ∈ T) {x : ℕ} (h : x ∈ spanSet T o t) : o+x ∈ T := by
  rcases mem_union.mp h with h|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [Nat.add_sub_of_le (mem_Ico.mp (mem_inter.mp hx).1).1]
    exact (mem_inter.mp hx).2
  rwa [mem_singleton.mp h]

lemma span_dvd (gcd : (spanSet T o t).gcd id = d)
    (hi : o+t ∈ T) {k : ℕ} (all : ∀ x ∈ T, (x:ZMod k)=(o:ZMod k)) : k ∣ d := by
  rw [← gcd]
  apply Finset.dvd_gcd
  intro x hx
  have h := all _ (span_mem hi hx)
  rw [Nat.cast_add] at h
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (add_left_cancel (h.trans (add_zero _).symm))

lemma span_class (gcd : (spanSet T o t).gcd id = d) {x : ℕ} (hx : x ∈ Ico o (o+t) ∩ T) :
    (x:ZMod d)=(o:ZMod d) := by
  have h : x-o ∈ spanSet T o t := mem_union_left _ (mem_image_of_mem _ hx)
  have e : d ∣ x-o := gcd ▸ gcd_dvd (f:=id) h
  have v := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr e
  rwa [Nat.cast_sub (mem_Ico.mp (mem_inter.mp hx).1).1,sub_eq_zero] at v

lemma span_bound (dp : 0<d) (tp : 0<t) (gcd : (spanSet T o t).gcd id = d)
    (big : (b-β)*t ≤ (#(Ico o (o+t) ∩ T):ℚ)) : b-β ≤ 1/(d:ℚ) := by
  have dv : d ∣ t := gcd ▸ gcd_dvd (f:=id) span_top
  have length : t=d*(t/d) := (Nat.mul_div_cancel' dv).symm
  have sub : Ico o (o+t) ∩ T ⊆ lane (o:ZMod d) (Ico o (o+t)) :=
    fun _ h => mem_filter.mpr ⟨(mem_inter.mp h).1,span_class gcd h⟩
  have le := card_le_card sub
  rw [class_exact _ dp length] at le
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr tp)
  apply big.trans
  apply (Nat.cast_le.mpr le).trans
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (Nat.cast_pos.mpr dp)]
  exact_mod_cast Nat.div_mul_le_self _ _
end CycleLengths.Raise
