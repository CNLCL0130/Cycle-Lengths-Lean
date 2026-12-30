import CycleLengths.FixMesh
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {P R : Row} {big : ℕ → Row} {dest₀ : ℕ → ℕ} {dense : ℕ → Prop}

variable {K E : ℚ}
open scoped Classical
variable {G : Row} {C N Q : ℕ}
variable {O : Row} {Z₀ Q₁ : ℕ}
variable {B₀ q₀ h₀ w₀ b₀ Q₀ : ℕ}

open Cal

lemma Board.end_bound (s : Board n H σ) : #(activeEnds H σ) ≤ n :=
  (card_le_card (show activeEnds H σ ⊆ range n from fun _ h => mem_range.mpr (s.fits h))).trans
    (card_range n).le

/-- Lemma 3.10. The lower saving threshold x may vary.
The upper threshold m is at least a fixed fraction of the row length. -/
theorem lemma3_10 (ep : 0<ε) (small : ε ≤ 1) (q₀ J M₀ : ℕ) :
    ∃ K : ℕ, 0<K ∧ ∀ n r x m : ℕ, K*(r+1+x) ≤ n+1 → n+1 ≤ J*m →
      ∀ T f M, Arrows (n+1) T f → (∀ i, #(heads T f {i}) ≤ r) → #M ≤ M₀ →
        Stalled n T f M ε x m → Packed (n+1) T f M q₀ r K := by
  obtain ⟨L,lp,ratio⟩ := driftFactor ep
  let B₀ := auditScale q₀ L
  choose cut limit cp menu' using fun N => menu N L B₀ q₀
  let base := 8*(2*J)+2*B₀*M₀
  obtain ⟨Q,cond,refine⟩ := refine_line ℕ (3*L) B₀ 1 base cut cp
  let K := 1+B₀*M₀+Q.sup id+Q.sup limit
  refine ⟨K,by unfold K;omega,?_⟩
  intro n r x m size large T f M ar cap marks stalled
  obtain ⟨σ,s⟩ := ar.board
  obtain ⟨ρ,dc⟩ := s.decode cap
  let H := tokens T f
  let w := 2*(n+1)
  have hn : 0<w := by unfold w;omega
  obtain ⟨N,i,D,_,e,_,fine,mid⟩ := refine w hn {range w \ H} (by simp)
    (activeEnds H σ) (fun i => apart i (σ i)) s.board.end_bound
  obtain ⟨d,z⟩ := cond N i
  have np : 0<N := (Nat.zero_le _).trans_lt d
  have nl : N ≤ Q.sup id := le_sup (f:=id) i
  have kl := le_sup (f:=limit) i
  have a : K ≤ w := (Nat.le_mul_of_pos_right _ (by omega)).trans
    (size.trans (by unfold w;omega))
  have b : limit N ≤ K := by unfold K;omega
  have c : limit N*(r+1+x) ≤ w := (Nat.mul_le_mul_right _ b).trans
    (size.trans (by unfold w;omega))
  have y : B₀*#(excluded T f M) ≤ w := by
    rw [excl_size]
    apply (Nat.mul_le_mul_left _ (width_budget T f M cap)).trans
    rw [← mul_assoc]
    exact (Nat.mul_le_mul ((Nat.mul_le_mul_left B₀ marks).trans (by unfold K;omega : B₀*M₀ ≤ K))
      (Nat.le_add_right (r+1) x)).trans (size.trans (by unfold w;omega))
  have l : 2*B₀*#(M.image (location T f)) ≤ N :=
    (Nat.mul_le_mul_left _ (card_image_le.trans marks)).trans ((Nat.le_add_left _ _).trans d.le)
  have t : (1+ε)*x+8+24*((r:ℚ)+1) ≤ 40*((r:ℚ)+1+x) := by
    linarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℚ) x),
      Nat.cast_nonneg (α:=ℚ) x,Nat.cast_nonneg (α:=ℚ) r]
  have bound : w ≤ 2*J*m := by rw [mul_assoc];exact Nat.mul_le_mul_left _ large
  have bar := stalled.barrier dc ep.le small
  obtain ⟨t',b',k,pt,kk,ord,S,P,cost,acc,net⟩ := coarse_stage s.board bar ep small lp ratio
    (cp N) hn z np (nl.trans ((by unfold K;omega : Q.sup id ≤ K).trans a))
    bound ((Nat.le_add_right _ _).trans d.le) l (menu' N) c t fine e y mid
  exact ⟨k,kk.trans b,ord.exit s bar pt cost acc net⟩
end CycleLengths.Shorten
