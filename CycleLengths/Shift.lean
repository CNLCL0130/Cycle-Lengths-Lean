import CycleLengths.Classes
namespace CycleLengths.Raise
open Finset Mesh
open scoped Pointwise
variable {t d L m i o n M : ℕ} {X Y B : Row} {β b : ℚ}

structure Window (d M L n o t m : ℕ) (β b : ℚ) (B : Row) : Prop where
  dp : 0<d
  mp : 0<m
  length : t = d*m
  fit : o+2*t ≤ n
  big : n ≤ L*t
  err : 1 ≤ β*t
  mult : Multiple M β
  bp : 0 ≤ b-β
  gap : (b-β)*Nat.gcd t M ≤ 1
  size : (b-β)*t ≤ (#B:ℚ)
  zero : 0 ∈ B
  gcd : B.gcd id = 1
  ub : ∀ x ∈ B, x ≤ m
  endB : m ∈ B

lemma Window.tp (w : Window d M L n o t m β b B) : 0<t := by
  rw [w.length]
  exact Nat.mul_pos w.dp w.mp

lemma Window.cap (w : Window d M L n o t m β b B) : (1/(d:ℚ))*t=m := by
  rw [w.length,Nat.cast_mul,← mul_assoc,one_div,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr w.dp.ne'),one_mul]

lemma height {r : ZMod d} (w : Window d M L n o t m β b B) {v : ℕ}
    (hv : v ∈ lane (r+(o:ZMod d)) (Ico (i+o+t) (i+o+t+t)))
    (add : ∀ x ∈ X, ∀ k ∈ B, x+o+d*k ∈ Y)
    (miss : v ∉ Y) :
    #(Ico (v-o-t) (v-o-t+t) ∩ lane r X) + #(B.erase 0) ≤ m := by
  let J := Ico (v-o-t) (v-o-t+t)
  let f := fun k => v-o-d*k
  let A := J ∩ lane r X
  have bound (k) (hk : k ∈ B.erase 0) : 0 < d*k ∧ d*k ≤ t := by
    obtain ⟨h,e⟩ := mem_erase.mp hk
    exact ⟨Nat.mul_pos w.dp (Nat.pos_of_ne_zero h), w.length.symm ▸ Nat.mul_le_mul_left d (w.ub k e)⟩
  obtain ⟨hx,hr⟩ := mem_filter.mp hv
  obtain ⟨vl,vu⟩ := mem_Ico.mp hx
  have cards : #((B.erase 0).image f) = #(B.erase 0) := by
    apply card_image_of_injOn
    intro a ha b hb e
    have := bound a ha
    have := bound b hb
    apply Nat.eq_of_mul_eq_mul_left w.dp
    unfold f at e
    omega
  have dis : Disjoint A ((B.erase 0).image f) := by
    apply disjoint_left.mpr
    intro x xA xB
    obtain ⟨k,hk,rfl⟩ := mem_image.mp xB
    have := bound k hk
    have g := add (f k) (mem_filter.mp (mem_inter.mp xA).2).1 k (mem_erase.mp hk).2
    rw [show f k+o+d*k=v by unfold f;omega] at g
    exact miss g
  have sub : A ∪ (B.erase 0).image f ⊆ lane r J := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_filter.mpr ⟨(mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).2⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    have := bound k hk
    refine mem_filter.mpr ⟨mem_Ico.mpr (by unfold f;omega),?_⟩
    unfold f
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),hr,Nat.cast_mul,ZMod.natCast_self,
      zero_mul,sub_zero,add_sub_cancel_right]
  rw [← cards,← card_union_of_disjoint dis]
  exact (card_le_card sub).trans (class_upper r w.dp w.length.le)

lemma normalize_lane (r : ZMod d) (dp : 0<d) (length : t=d*m)
    (ne : (Ico i (i+t) ∩ lane r X).Nonempty) :
    ∃ A : Row, A.Nonempty ∧ (∀ x ∈ A, x<m) ∧ #A = #(Ico i (i+t) ∩ lane r X) ∧
      ∃ a : ℕ, (a:ZMod d) = r ∧ ∀ z ∈ A, a+d*z ∈ Ico i (i+t) ∩ X := by
  let S := Ico i (i+t) ∩ lane r X
  let a := S.min' ne
  let f := fun x : ℕ => (x-a)/d
  have la : a ∈ S := min'_mem S ne
  have al : i ≤ a := (mem_Ico.mp (mem_inter.mp la).1).1
  have rr (x) (hx : x ∈ S) : (x:ZMod d) = r := (mem_filter.mp (mem_inter.mp hx).2).2
  have ll (x) (hx : x ∈ S) : a ≤ x := min'_le S x hx
  refine ⟨S.image f,ne.image _,?_,?_,a,rr a la,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := (mem_Ico.mp (mem_inter.mp hy).1).2
    have := ll y hy
    exact (Nat.div_lt_iff_lt_mul dp).mpr (by rw [Nat.mul_comm];omega)
  · apply card_image_of_injOn
    intro x hx y hy e
    exact class_inj r (ll x hx) (ll y hy) (rr x hx) (rr y hy) e
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have h : d ∣ x-a := by
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.cast_sub (ll _ hx),rr _ hx,rr _ la,sub_self]
  unfold f
  rw [Nat.mul_div_cancel' h,Nat.add_sub_of_le (ll _ hx)]
  exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
end CycleLengths.Raise
