import CycleLengths.Shift

namespace CycleLengths.Raise
open Finset Mesh
open scoped Pointwise
variable {t d L m i o n M : ℕ} {X Y B H A : Row} {β b : ℚ} {r : ZMod d}

lemma summed (w : Window d M L n o t m β b B)
    (add : ∀ x ∈ X, ∀ k ∈ B, x+o+d*k ∈ Y) {a : ℕ}
    (cover : ∀ z ∈ A, a+d*z ∈ Ico i (i+t) ∩ X) (ar : (a:ZMod d)=r) :
    #(A+B) ≤ #(Ico (i+o) (i+o+2*t) ∩ lane (r+(o:ZMod d)) Y) := by
  apply card_le_card_of_injOn (fun z => a+o+d*z)
  · intro z hz
    obtain ⟨x,hx,k,hk,rfl⟩ := mem_add.mp hz
    obtain ⟨u,v⟩ := mem_inter.mp (cover x hx)
    obtain ⟨l,f⟩ := mem_Ico.mp u
    have le := Nat.mul_le_mul_left d (w.ub _ hk)
    rw [← w.length] at le
    refine mem_inter.mpr ⟨mem_Ico.mpr (by rw [Nat.mul_add];omega),mem_filter.mpr ⟨?_,?_⟩⟩
    · rw [Nat.mul_add,show a+o+(d*x+d*k)=a+d*x+o+d*k by omega]
      exact add _ v k hk
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,ar]
  intro x _ y _ e
  exact Nat.eq_of_mul_eq_mul_left w.dp (Nat.add_left_cancel e)

lemma high_density (w : Window d M L n o t m β b B)
    (add : ∀ x ∈ X, ∀ k ∈ B, x+o+d*k ∈ Y) (cell : H = Ico i (i+n))
    (rx : Regular (lane r X) H β L) (ry : Regular (lane (r+(o:ZMod d)) Y) H β L)
    (high : (m:ℚ)+3*β*t < (mean (lane r X) H+b)*t) :
    1/(d:ℚ)-β ≤ mean (lane (r+(o:ZMod d)) Y) H := by
  have size : #H=n := by rw [cell,Nat.card_Ico];omega
  have fit := w.fit
  have big : #H ≤ L*t := by rw [size]; exact w.big
  have upper := (ry.control (i:=i+o+t) (by rw [cell];exact Ico_subset_Ico (by omega) (by omega)) big).2
  have sub : lane (r+(o:ZMod d)) (Ico (i+o+t) (i+o+t+t)) ⊆
      Ico (i+o+t) (i+o+t+t) ∩ lane (r+(o:ZMod d)) Y := by
    intro v hv
    obtain ⟨l,e⟩ := mem_filter.mp hv
    obtain ⟨u,z⟩ := mem_Ico.mp l
    refine mem_inter.mpr ⟨l,mem_filter.mpr ⟨?_,e⟩⟩
    by_contra h
    have miss := height w hv add h
    have count := card_erase_add_one w.zero
    have lower := (rx.control (i:=v-o-t) (by rw [cell];exact Ico_subset_Ico (by omega) (by omega)) big).1
    have c : (#(Ico (v-o-t) (v-o-t+t) ∩ lane r X):ℚ) + #B ≤ (m:ℚ)+1 := by
      exact_mod_cast (show #(Ico (v-o-t) (v-o-t+t) ∩ lane r X)+#B ≤ m+1 by omega)
    linarith [w.err,w.size]
  have s := card_le_card sub
  rw [class_exact _ w.dp w.length] at s
  have le := (Nat.cast_le.mpr s).trans upper
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr w.tp)
  rw [sub_mul,w.cap]
  linarith

theorem one_step (w : Window d M L n o t m β b B)
    (add : ∀ x ∈ X, ∀ k ∈ B, x+o+d*k ∈ Y) (cell : H = Ico i (i+n))
    (rx : Regular (lane r X) H β L) (ry : Regular (lane (r+(o:ZMod d)) Y) H β L)
    (p : 2*β ≤ mean (lane r X) H) :
    min (1/(d:ℚ)) (mean (lane r X) H + b/2) - 5*β ≤ mean (lane (r+(o:ZMod d)) Y) H := by
  have pos : 0 < (t:ℚ) := Nat.cast_pos.mpr w.tp
  rcases lt_or_ge ((m:ℚ)+3*β*t) ((mean (lane r X) H+b)*t) with high|low
  · have h := high_density w add cell rx ry high
    have be : 0 ≤ β := nonneg_of_mul_nonneg_left (by linarith [w.err] : 0 ≤ β*t) pos
    linarith [min_le_left (1/(d:ℚ)) (mean (lane r X) H+b/2)]
  have size : #H=n := by rw [cell,Nat.card_Ico];omega
  have fit := w.fit
  have big : #H ≤ L*t := by rw [size]; exact w.big
  have lower := (rx.control (i:=i) (by rw [cell];exact Ico_subset_Ico le_rfl (by omega)) big).1
  have ne : (Ico i (i+t) ∩ lane r X).Nonempty := by
    apply card_pos.mp
    apply (Nat.cast_pos (α:=ℚ)).mp
    exact lt_of_lt_of_le (by linarith [w.err,mul_le_mul_of_nonneg_right p pos.le]) lower
  obtain ⟨A,ha,ua,ca,a,ar,cov⟩ := normalize_lane r w.dp w.length ne
  have up := (ry.control (i:=i+o) (t:=2*t) (by rw [cell];exact Ico_subset_Ico (by omega) (by omega))
    (big.trans (Nat.mul_le_mul_left _ (by omega)))).2
  have hi := (Nat.cast_le.mpr (summed w add cov ar)).trans up
  rw [Nat.cast_mul,Nat.cast_ofNat] at hi
  rw [← ca] at lower
  have u := low_density w.mp w.tp (by rw [w.length];exact dvd_mul_left _ _) w.mult
    w.bp w.gap w.size w.zero w.gcd w.ub w.endB ha ua low w.err lower hi
  linarith [min_le_right (1/(d:ℚ)) (mean (lane r X) H+b/2)]
end CycleLengths.Raise
