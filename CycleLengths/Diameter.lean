import CycleLengths.Supply
namespace CycleLengths.Raise
open Finset Mesh
variable {M D L n w d e : ℕ} {β b : ℚ} {T U : Row}

lemma Supply.window (s : Supply M (n/L) β b T)
    (mp : 0<M) (mult : Multiple M β) (lp : 6 ≤ L) (be : 0 < β)
    (err : 1 ≤ β*(n/L:ℕ)) (bp : 10*β ≤ b) (cp : 1/(D:ℚ) ≤ b-β) (dp : 0<D) :
    ∃ d : ℕ, Period M d T ∧ d ≤ D ∧ b ≤ 1/(d:ℚ)+β ∧ Admits d M L n β b T := by
  letI : NeZero M := ⟨mp.ne'⟩
  let w := n/L
  have high : 0<b-β := by linarith
  obtain ⟨o,t,ol,l,u,lo,hi,gap⟩ := s.ends mp high
  have wt : w<t := by unfold w;omega
  have fit : o+2*t ≤ n := by
    have v := (Nat.mul_le_mul_right w lp).trans (Nat.mul_div_le n L)
    unfold w at v
    omega
  have big : n ≤ L*t :=
    (Nat.lt_mul_div_succ n (by omega : 0<L)).le.trans (Nat.mul_le_mul_left _ wt)
  have tp : 0<t := Nat.zero_le w |>.trans_lt wt
  have er := err.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr wt.le) be.le)
  let d := (spanSet T o t).gcd id
  have gcd : (spanSet T o t).gcd id = d := rfl
  have p : 0<d := Nat.pos_of_dvd_of_pos (gcd_dvd (f:=id) span_top) tp
  obtain ⟨hit,size⟩ := s.cover (Ico o (o+t))
    (fun _ h => mem_range.mpr ((mem_Ico.mp h).2.trans u)) ⟨_,_,rfl⟩
    (by rw [Nat.card_Ico];omega)
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at size
  have cap := span_bound p tp gcd size
  have bd : d ≤ D := by
    have h := cp.trans cap
    rw [one_div,one_div,inv_le_inv₀ (Nat.cast_pos.mpr dp) (Nat.cast_pos.mpr p)] at h
    exact Nat.cast_le.mp h
  have dv : d ∣ M := by
    apply mult d p
    exact (lt_div_iff₀ (Nat.cast_pos.mpr p)).mp (by linarith)
  exact ⟨d,from_span gcd p dv lo hi hit,bd,by linarith,
    build_window mult high.le tp fit big er lo hi gap gcd p size⟩

def Across (M : ℕ) (T U : Row) :=
  ∀ x ∈ T, ∃ y ∈ U, ((x+y+2 : ℕ):ZMod M)=0

lemma Across.descend (a : Across M T U) (p : Period M e U) :
    ∀ x ∈ T, ∃ y ∈ U, (x:ZMod e)+(y:ZMod e) = -2 := by
  intro x hx
  obtain ⟨y,hy,g⟩ := a _ hx
  refine ⟨y,hy,?_⟩
  have h := cast_down p.div (g.trans (Nat.cast_zero (R:=ZMod M)).symm)
  rwa [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero,add_eq_zero_iff_eq_neg] at h

lemma Across.div (a : Across M T U) (p : Period M d T) (q : Period M e U) : e ∣ d := by
  apply p.greatest
  intro x hx y hy
  obtain ⟨v,hv,u⟩ := a.descend q _ hx
  obtain ⟨z,hz,t⟩ := a.descend q _ hy
  rw [q.same v hv z hz] at u
  exact add_right_cancel (u.trans t.symm)

lemma Across.paired (a : Across M T U) (a' : Across M U T)
    (p : Period M d T) (q : Period M e U) :
    d=e ∧ ∀ v ∈ T, ∀ u ∈ U, (v:ZMod d)+u = -2 := by
  have same := Nat.dvd_antisymm (a'.div q p) (a.div p q)
  subst e
  refine ⟨rfl,?_⟩
  intro v hv u hu
  obtain ⟨y,hy,h⟩ := a.descend q _ hv
  rwa [q.same u hu y hy]
end CycleLengths.Raise
