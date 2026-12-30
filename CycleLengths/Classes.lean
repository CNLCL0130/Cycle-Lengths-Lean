import CycleLengths.Period
namespace CycleLengths.Raise
open Finset Mesh
open scoped Pointwise
variable {t d L m i j : ℕ} {X H A : Row} {β p : ℚ}

def Regular (X H : Row) (β : ℚ) (L : ℕ) :=
  ∀ K ⊆ H, Interval K → #H ≤ L*#K → |mean X K - mean X H| ≤ β

def lane {d : ℕ} (r : ZMod d) (X : Row) := X.filter fun i : ℕ => (i:ZMod d) = r

lemma lane_sum (d) [NeZero d] (H : Row) : ∑ r : ZMod d, #(lane r H) = #H := by
  simpa [lane] using sum_card_fiberwise_eq_card_filter H univ (fun i : ℕ => (i:ZMod d))

lemma class_inj (r : ZMod d) {x y : ℕ} (l : i ≤ x) (u : i ≤ y) (a : (x:ZMod d) = r)
    (b : (y:ZMod d) = r) (q : (x-i)/d = (y-i)/d) : x=y := by
  have e : x-i ≡ y-i [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_sub l,Nat.cast_sub u,a,b]
  have t := Nat.mod_add_div (x-i) d
  rw [show (x-i)%d=(y-i)%d from e,q,Nat.mod_add_div] at t
  omega

lemma class_upper (r : ZMod d) (dp : 0<d) (size : t ≤ d*m) :
    #(lane r (Ico i (i+t))) ≤ m := by
  rw [← card_range m]
  apply card_le_card_of_injOn (fun x => (x-i)/d)
  · intro x hx
    obtain ⟨l,u⟩ := mem_Ico.mp (mem_filter.mp hx).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul dp).mpr (by rw [Nat.mul_comm];omega))
  intro x hx y hy eq
  obtain ⟨xl,xr⟩ := mem_filter.mp hx
  obtain ⟨yl,yr⟩ := mem_filter.mp hy
  exact class_inj r (mem_Ico.mp xl).1 (mem_Ico.mp yl).1 xr yr eq

lemma class_exact (r : ZMod d) (dp : 0<d) (size : t = d*m) :
    #(lane r (Ico i (i+t))) = m := by
  letI : NeZero d := ⟨dp.ne'⟩
  refine Nat.le_antisymm (class_upper r dp size.le) ?_
  let v := (r-i).val
  have l : v<d := ZMod.val_lt _
  have e : (v:ZMod d)=r-i := ZMod.natCast_zmod_val _
  rw [← card_range m]
  apply card_le_card_of_injOn (fun k => i+v+d*k)
  · intro k hk
    have s := Nat.mul_le_mul_left d (mem_range.mp hk)
    rw [Nat.mul_succ] at s
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,e,zero_mul,add_zero]
    rw [add_comm,sub_add_cancel]
  intro x _ y _ eq
  exact Nat.eq_of_mul_eq_mul_left dp (Nat.add_left_cancel eq)

lemma class_error (r : ZMod d) (dp : 0<d) (int : Interval H) :
    (#(lane r H):ℚ) ≤ (#H:ℚ) / d + 1 := by
  obtain ⟨x,y,h⟩ := int
  subst H
  by_cases xy : x≤y
  · have e := Nat.lt_mul_div_succ (y-x) dp
    have l := class_upper (i:=x) r dp e.le
    rw [Nat.add_sub_of_le xy] at l
    rw [Nat.card_Ico]
    have le : (#(lane r (Ico x y)):ℚ) ≤ ((y-x)/d:ℕ) + (1:ℚ) := by exact_mod_cast l
    apply le.trans
    apply add_le_add _ le_rfl
    apply (le_div_iff₀ (Nat.cast_pos.mpr dp)).mpr
    exact_mod_cast Nat.div_mul_le_self (y-x) d
  rw [Ico_eq_empty_of_le (by omega : y ≤ x)]
  simp [lane]

lemma card_mean (X H : Row) : mean X H * #H = #(H ∩ X) := by
  rw [mean_eq]
  by_cases e : H.Nonempty
  · rw [div_mul_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr (card_pos.mpr e)))]
  simp [not_nonempty_iff_eq_empty.mp e]

lemma Regular.control (reg : Regular X H β L) (sub : Ico i (i+t) ⊆ H) (big : #H ≤ L*t) :
    (mean X H-β)*t ≤ (#(Ico i (i+t) ∩ X):ℚ) ∧
      (#(Ico i (i+t) ∩ X):ℚ) ≤ (mean X H+β)*t := by
  have c : #(Ico i (i+t))=t := by rw [Nat.card_Ico];omega
  obtain ⟨l,u⟩ := abs_le.mp (reg _ sub ⟨_,_,rfl⟩ (by rwa [c]))
  rw [← card_mean,c]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)⟩
end CycleLengths.Raise
