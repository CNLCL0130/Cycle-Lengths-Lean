import CycleLengths.ScaleLoss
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


lemma initial_cost (s : Board n H σ) (p : 0<N) (cut : n ≤ Q₀*w₀)
    (band : B₀*#(middle n N Q₀ H σ) ≤ n) (f : B₀*#F ≤ n) (m : B₀*#M*unitWidth n N ≤ n)
    (e : B₀*#D ≤ n) :
    ∃ O P, LongEnds n N H σ M F D O ∧ Accounts H σ w₀ P O ∧ B₀*#P ≤ 7*n := by
  obtain ⟨O,P,l,t,k⟩ := s.long p cut M F D
  exact ⟨O,P,l,t,(Nat.mul_le_mul_left _ k).trans (by linarith)⟩

lemma selection_cost (p : 0<C) (g : 8*B₀*N ≤ C) (e : 4*B₀*Z₀*#D ≤ n)
    (c : C*#A ≤ 8*N*n+4*C*Z₀*#D) : B₀*#A ≤ 2*n := by
  apply Nat.le_of_mul_le_mul_left _ p
  linarith [Nat.mul_le_mul_left B₀ c,Nat.mul_le_mul_right n g,Nat.mul_le_mul_left C e]

lemma Accounts.next (l : Accounts H σ w₀ P O) (p : B₀*#P ≤ 7*n)
    (a : B₀*#(O \ S) ≤ 2*n) (c : B₀*#(S \ R) ≤ 2*n) :
    ∃ D, B₀*#D ≤ 11*n ∧ Accounts H σ w₀ D R := by
  refine ⟨_,?_,(l.shrink S).shrink R⟩
  apply (Nat.mul_le_mul_left _ ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))).trans
  linarith

structure FineCosts (n N t C r h B₀ w₀ L : ℕ) (v E : ℚ) : Prop where
  lower : 8*B₀*N ≤ C
  small : B₀*t*r ≤ n
  error : 4*C*t*r ≤ h
  budget : Allowance n B₀ t w₀ v E
  localBound : 6*L*(1/(C:ℚ))*unitWidth n t+2*L*(2*(r:ℚ)) ≤ E
  ve : 2*v ≤ E
  refining : N ∣ t

structure OrderCosts (n t r b₀ k q₀ L w₀ h₀ : ℕ) (u v : ℚ) : Prop where
  slack : Slack r w₀ L h₀ u v
  pay : 4*coefficient L*(4*w₀+2+h₀) ≤ b₀
  zz : 2*v ≤ b₀
  tiny : 4*L*u < b₀
  gap : r<b₀
  short : room k q₀*w₀<n
  size : q₀ ≤ k
  groups : (q₀*(t^2+1))^2 ≤ k
  cost : q₀*sortingCost t k b₀ r ≤ n

theorem LongEnds.network (l : LongEnds n N H σ M F D O) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (ep : 0 ≤ ε) (small : ε ≤ 1)
    (lim : 4*unitWidth n N ≤ m) (ac : Accounts H σ w₀ P O)
    (cl : Classified H O (label n N) (patches n N M r) dense ε L v)
    (p : auditScale q₀ L*#P ≤ 7*n)
    (test : TestsOK n N t C Z₀ Q Q₁ L r w b d h u v)
    (cost : FineCosts n N t C r h (auditScale q₀ L) w₀ L v E)
    (ord : OrderCosts n t r b₀ k q₀ L w₀ h₀ u v)
    (f : Fine n t (2*C) Q₁ (pigment H O σ (label n N) N) U)
    (e : 4*auditScale q₀ L*Z₀*#U ≤ n) :
    ∃ R D, q₀*#D ≤ n ∧ Accounts H σ w₀ D R ∧
      Net H σ M F ε r m L b₀ R (label n t) (patches n t M r) := by
  obtain ⟨S,m,v,z,trim⟩ := l.zone s test.colors test.mesh cost.refining lim r
  have initial : auditScale q₀ L*#(O \ S) ≤ 2*n :=
    (Nat.mul_le_mul_left _ v).trans (by linarith [cost.small])
  have gap : 2*C*#(O \ S) ≤ h := (Nat.mul_le_mul_left _ v).trans (by linarith [cost.error])
  obtain ⟨x,y,c⟩ := test.selection z s U
  have pos := (test.quota 0 test.mesh).pos
  obtain ⟨P',bound,now⟩ := ac.next p initial (selection_cost pos cost.lower e c)
  have pay := test.all_pay z s m gap f o ep small (cl.shrink m) trim cost.localBound cost.ve
  obtain ⟨R,_,A,i,j,k⟩ := cost.budget.network y s o now ((cl.shrink m).shrink x) pay
    bound (label_count test.mesh (y.fits s)) ep ord.slack ord.pay ord.zz
  exact ⟨R,A,i,j,k⟩
end CycleLengths.Shorten
