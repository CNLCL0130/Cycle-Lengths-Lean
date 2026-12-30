import CycleLengths.Contrasting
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

variable {B₀ q₀ : ℕ}

def massFactor (L : ℕ) := L*((2*L+1)*12+4)+1
def auditScale (q₀ L : ℕ) := q₀*(1+24*coefficient L)*(11+2*massFactor L)

structure Allowance (n B₀ t w : ℕ) (v E : ℚ) : Prop where
  leaks : B₀*t*(4*w+2) ≤ n
  positive : 0 ≤ v
  density : B₀*t*v ≤ n
  cost : 0 ≤ E
  localCost : B₀*t*E ≤ 4*(n:ℚ)

lemma Allowance.pool (a : Allowance n B₀ t w v E)
    (p : B₀*#P ≤ 11*n) (c : i ≤ t) (L : ℕ) :
    B₀*poolCost L w (2*L) v E #P i ≤ (massFactor L:ℚ)*n := by
  have x : (B₀:ℚ)*#P ≤ 11*n := by exact_mod_cast p
  have k : (B₀:ℚ)*i ≤ B₀*t := by exact_mod_cast Nat.mul_le_mul_left B₀ c
  have l : (B₀:ℚ)*i*(4*w+2) ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B₀ c)).trans a.leaks
  have h : (B₀:ℚ)*i*v ≤ n := (mul_le_mul_of_nonneg_right k a.positive).trans a.density
  have e : (B₀:ℚ)*i*E ≤ 4*(n:ℚ) := (mul_le_mul_of_nonneg_right k a.cost).trans a.localCost
  unfold poolCost massFactor
  push_cast
  have full : (B₀:ℚ)*#P+B₀*i*(4*w+2) ≤ 12*n := by linarith
  linarith [mul_le_mul_of_nonneg_left full (by positivity : (0:ℚ) ≤ L*(2*L+1)),
    mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℚ) L)]

lemma Allowance.reduce (a : Allowance n B₀ t w v E)
    (z : Zoning H σ M F r m S tag dest₀ pieces big) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (l : Accounts H σ w P S)
    (cl : Classified H S dest₀ big dense ε L v)
    (h : ∀ i ∈ offending S σ tag dest₀ dense,
      Contributes H (entersD S σ dest₀ dense) L (2*L) v E (pieces i))
    (p : B₀*#P ≤ 11*n) (c : #(S.image tag) ≤ t) :
    ∃ R ⊆ S, ∃ D, B₀*#D ≤ (11+2*massFactor L)*n ∧
      Accounts H σ w D R ∧ Roles H σ M F ε r m w L u v D R tag pieces := by
  obtain ⟨R,q,y,k⟩ := z.reduce s o l.influx cl.rich (by positivity) h
  have t' := a.pool p ((offending_count S σ tag dest₀ dense).trans c) L
  have j : B₀*#(S \ R) ≤ 2*massFactor L*n := by
    have g := mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℚ) B₀)
    have e : (B₀:ℚ)*#(S \ R) ≤ 2*massFactor L*n := by linarith
    exact_mod_cast e
  refine ⟨R,q,_,?_,l.shrink R,k⟩
  apply (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
  rw [Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add p j

theorem Allowance.network (a : Allowance n (auditScale q₀ L) t w v E)
    (z : Zoning H σ M F r m S tag dest₀ pieces big) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (l : Accounts H σ w P S)
    (cl : Classified H S dest₀ big dense ε L v)
    (h : ∀ i ∈ offending S σ tag dest₀ dense,
      Contributes H (entersD S σ dest₀ dense) L (2*L) v E (pieces i))
    (p : auditScale q₀ L*#P ≤ 11*n) (c : #(S.image tag) ≤ t)
    (ep : 0 ≤ ε) (sl : Slack r w L h₀ u v)
    (pay : 4*coefficient L*(4*w+2+h₀) ≤ b) (zz : 2*v ≤ b) :
    ∃ R ⊆ S, ∃ D, q₀*#D ≤ n ∧ Accounts H σ w D R ∧ Net H σ M F ε r m L b R tag pieces := by
  obtain ⟨T,f,D,d,l',r'⟩ := a.reduce z s o l cl h p c
  obtain ⟨R,g,r₁,net⟩ := r'.network s ep sl pay zz
  refine ⟨R,Subset.trans g f,_,?_,l'.shrink R,net⟩
  have k : q₀*(1+24*coefficient L)*#D ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 11+2*massFactor L by omega)
    unfold auditScale at d
    rw [mul_comm (11+2*massFactor L),mul_right_comm _ #D]
    exact d
  apply (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add_left r₁ _)).trans
  exact (show q₀*(#D+24*coefficient L*#D)=q₀*(1+24*coefficient L)*#D by ring).le.trans k
end CycleLengths.Shorten
