import CycleLengths.PartialSums
import CycleLengths.PieceJoin
namespace CycleLengths.Shorten
open Finset Mesh Raise SimpleGraph
variable {S R W : Row} {q δ d n u B k t : ℕ}

theorem longer (w : Steps S q δ) (a : Smooth R d δ) (small : ∀ x ∈ R, x ≤ B)
    (qu : q ≤ u) (hit : ∀ s ∈ S, ∀ x ∈ R, s+x < u → s+x ∈ W) :
    (d-1)*(q-B) ≤ 2*d*#W := by
  let I := range ((q-B+1)/2)
  have lim (i) (hi : i ∈ I) : 2*i+B<q := by
    have z := mem_range.mp hi
    omega
  have r (i) (hi : i ∈ I) := w.round (t:=i) (by have := lim _ hi;omega)
  choose! j le s hs lo up using r
  let o := fun i => s i+2*j i
  have distinct : Set.InjOn o ↑I := by
    intro x hx y hy eq
    have := lo x hx
    have := lo y hy
    have := up x hx
    have := up y hy
    unfold o at eq;omega
  have use (i) (hi : i ∈ I) (x) (hx : x ∈ good R (2*j i)) : x ∈ R ∧ o i+x ∈ W := by
    obtain ⟨e,g⟩ := mem_filter.mp hx
    have := small _ e
    have := lim _ hi
    have := lo _ hi
    unfold o
    rw [Nat.add_assoc]
    exact ⟨e,hit _ (hs i hi) _ g (by omega)⟩
  have v := average (A:=fun i => good R (2*j i))
    (fun i hi => a.count _ (le i hi)) a.1 use distinct
  have l : q-B ≤ 2*#I := by unfold I;rw [card_range];omega
  exact (Nat.mul_le_mul_left (d-1) l).trans (by linarith)

theorem long_count (w : Steps S q δ) (a : Smooth R d δ) (dp : 0<d)
    (small : ∀ x ∈ R, x ≤ B) (qu : q ≤ u) (qn : q ≤ n)
    (hit : ∀ s ∈ S, ∀ x ∈ R, s+x < u → s+x ∈ W) :
    q ≤ 2*#W+B+n/d := by
  have v := longer w a small qu hit
  rw [Nat.sub_mul,one_mul] at v
  have loss : d*(q-B-2*#W) ≤ n := by
    rw [Nat.mul_sub,← Nat.mul_assoc d 2,Nat.mul_comm d 2]
    omega
  rw [Nat.mul_comm] at loss
  have := (Nat.le_div_iff_mul_le dp).mpr loss
  omega

theorem longer_paths {V : Type*} {G : SimpleGraph V} {P : Segment G n}
    (w : Steps S q δ) (a : Smooth R d δ) (dp : 0<d)
    (small : ∀ x ∈ R, x ≤ B) (qu : q ≤ u) (un : u ≤ n) (uq : u ≤ q+k)
    (hit : ∀ s ∈ S, ∀ x ∈ R, s+x ∈ P.savings) :
    u ≤ 2*#(P.savings ∩ range u)+B+n/d+k := by
  have v := long_count (W:=P.savings ∩ range u) w a dp small qu (qu.trans un)
    (fun i hi x hx l => mem_inter.mpr ⟨hit i hi x hx,mem_range.mpr l⟩)
  omega
end CycleLengths.Shorten
