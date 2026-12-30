import CycleLengths.Gap

namespace CycleLengths.Raise
open Finset Mesh Dense
variable {M D L n w o t m d : ℕ} {β b : ℚ} {T U : Row}

/-- On every sufficiently long interval the same residues occur. -/
structure Supply (M w : ℕ) (β b : ℚ) (T : Row) : Prop where
  many : (b-β)*M ≤ (#(residues M T):ℚ)
  cover : ∀ J ⊆ range (3*w), Interval J → w ≤ #J →
    residues M T ⊆ residues M (J ∩ T) ∧ (b-β)*#J ≤ (#(J ∩ T):ℚ)

structure Period (M d : ℕ) (T : Row) : Prop where
  pos : 0<d
  div : d ∣ M
  same : ∀ x ∈ T, ∀ y ∈ T, (x:ZMod d)=(y:ZMod d)
  greatest : ∀ k : ℕ, (∀ x ∈ T, ∀ y ∈ T, (x:ZMod k)=(y:ZMod k)) → k ∣ d

lemma Supply.ends [NeZero M] (s : Supply M w β b T)
    (mp : 0<M) (bp : 0<b-β) :
    ∃ o t : ℕ, o < w ∧ 2*w ≤ o+t ∧ o+t < 3*w ∧ o ∈ T ∧ o+t ∈ T ∧
      (b-β)*Nat.gcd t M ≤ 1 := by
  obtain ⟨r,hr,a,ap,small,ha⟩ := small_gap _ mp bp s.many
  obtain ⟨x,hx,vx⟩ := mem_image.mp ((s.cover (Ico 0 w)
    (by intro i hi;rw [mem_Ico] at hi;rw [mem_range];omega)
    ⟨_,_,rfl⟩ (by rw [Nat.card_Ico];omega)).1 hr)
  obtain ⟨y,hy,vy⟩ := mem_image.mp ((s.cover (Ico (2*w) (3*w))
    (by intro i hi;exact mem_range.mpr (mem_Ico.mp hi).2)
    ⟨_,_,rfl⟩ (by rw [Nat.card_Ico];omega)).1 ha)
  obtain ⟨hx,hxt⟩ := mem_inter.mp hx
  obtain ⟨hy,hyt⟩ := mem_inter.mp hy
  rw [mem_Ico] at hx hy
  refine ⟨x,y-x,hx.2,by omega,by omega,hxt,by rwa [Nat.add_sub_of_le (by omega)],?_⟩
  apply short_gap ap _ bp.le small
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_sub (by omega),vy,vx,add_comm,add_sub_cancel_right]

lemma cast_down {x y : ℕ} (dv : d ∣ M) (h : (x:ZMod M)=(y:ZMod M)) :
    (x:ZMod d)=(y:ZMod d) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd dv
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp h))

lemma from_span (gcd : (spanSet T o t).gcd id = d)
    (dp : 0<d) (dv : d ∣ M) (lo : o ∈ T) (hi : o+t ∈ T)
    (hit : residues M T ⊆ residues M (Ico o (o+t) ∩ T)) :
    Period M d T := by
  have eq (x) (hx : x ∈ T) : (x:ZMod d)=(o:ZMod d) := by
    obtain ⟨y,hy,ey⟩ := mem_image.mp (hit (mem_image_of_mem _ hx))
    exact (cast_down dv ey).symm.trans (span_class gcd hy)
  exact ⟨dp,dv,fun x hx y hy => (eq x hx).trans (eq y hy).symm,
    fun k h => span_dvd gcd hi (fun x hx => h x hx _ lo)⟩

lemma build_window (mult : Multiple M β) (bp : 0 ≤ b-β) (tp : 0<t)
    (fit : o+2*t ≤ n) (big : n ≤ L*t) (err : 1 ≤ β*t)
    (lo : o ∈ T) (hi : o+t ∈ T) (gap : (b-β)*Nat.gcd t M ≤ 1)
    (gcd : (spanSet T o t).gcd id = d) (dp : 0<d)
    (size : (b-β)*t ≤ (#(Ico o (o+t) ∩ T):ℚ)) :
    Admits d M L n β b T := by
  let A := spanSet T o t
  have zero : 0 ∈ A := span_zero tp lo
  have ub : top A ≤ t := span_le (top_mem zero)
  have r : Rich t t d A := ⟨zero,gcd,Nat.le_mul_of_pos_right t (card_pos.mpr ⟨0,zero⟩),ub⟩
  have dvd (x) (hx : x ∈ A) : d ∣ x := gcd ▸ gcd_dvd (f:=id) hx
  have dv : d ∣ t := dvd _ span_top
  have ct : #(normalizeSet d A) = #(Ico o (o+t) ∩ T) + 1 := by
    rw [← span_card]
    apply card_image_of_injOn
    intro x hx y hy e
    exact (Nat.mul_div_cancel' (dvd x hx)).symm.trans
      ((congrArg (d*·) e).trans (Nat.mul_div_cancel' (dvd y hy)))
  have length := (Nat.mul_div_cancel' dv).symm
  have mt : 0<t/d := Nat.pos_of_mul_pos_left (by rw [← length]; exact tp : 0<d*(t/d))
  refine ⟨o,t,t/d,normalizeSet d A,
    ⟨dp,mt,length,fit,big,err,mult,bp,gap,?_,(normalize dp r).1.1,
      (normalize dp r).1.2.1,?_,mem_image_of_mem _ (show t ∈ A from span_top)⟩,?_⟩
  · exact size.trans (Nat.cast_le.mpr (by rw [ct];omega))
  · intro x hx
    exact (le_top hx).trans (normalize dp r).1.2.2.2
  exact fun k hk => span_mem hi (restore r hk)
end CycleLengths.Raise
