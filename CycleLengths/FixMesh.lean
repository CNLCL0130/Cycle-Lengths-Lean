import CycleLengths.ChooseTests
namespace CycleLengths.Shorten.Cal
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
variable {A₀ D₀ J₀ : ℕ}


lemma Menu.solve (plan : Menu N L (auditScale q₀ L) q₀ Q₀ A₀)
    (s : Board n H σ) (o : Barrier H σ M F ε r m u)
    (lp : 0<L) (np : 0<N) (pp : 0<Q₀) (hn : 0<n) (two : ∃ j : ℕ, N=2^j)
    (ep : 0<ε) (small : ε ≤ 1) (ratio : 1 ≤ L*drift ε)
    (lim : 4*unitWidth n N ≤ m) (f : Fine n N (3*L) Q₀ {range n \ H} D)
    (a : A₀*(r+1+x) ≤ n) (u₀ : u ≤ 40*((r:ℚ)+1+x))
    (l : LongEnds n N H σ M F D O) (ac : Accounts H σ (unitWidth n Q₀) P O)
    (p : auditScale q₀ L*#P ≤ 7*n) :
    ∃ t b k, 0<t ∧ k ≤ A₀ ∧
      OrderCosts n t r b k q₀ L (unitWidth n Q₀) (2*unitWidth n Q₀) u (offset L (unitWidth n Q₀)) ∧
      ∃ R D, q₀*#D ≤ n ∧ Accounts H σ (unitWidth n Q₀) D R ∧
        Net H σ M F ε r m L b R (label n t) (patches n t M r) := by
  let B₀ := auditScale q₀ L
  let C := accuracy B₀ N L
  have cp : 0<C := by unfold C accuracy;omega
  have lower : 8*B₀*N ≤ C := by unfold C accuracy;omega
  have price : 12*B₀*L ≤ C := by unfold C accuracy;omega
  obtain ⟨t,s₀,g,k,high,bound,U,e,ff⟩ := plan.2 n hn
    (pigment H O σ (label n N) N) (pigment_bound _ _ _ _ _)
  have tp := np.trans s₀
  obtain ⟨z,y,j⟩ := widths pp bound a
  let w₀ := unitWidth n Q₀
  have rp : r+1 ≤ w₀ := by change r+1 ≤ unitWidth n Q₀;omega
  have u' : u ≤ w₀ := u₀.trans (by exact_mod_cast y)
  obtain ⟨i,j',k'⟩ := threshold_le high
  have m₀ := i.trans j
  have s' := unit_decreases ((scale_pos cp L tp).trans_le (gauge_size N C L t)) i n
  obtain ⟨w,b,d,test⟩ := tests cp lp tp np m₀ s' (by omega : r ≤ w₀) u'
  have ord := order lp rp u' (unit_small pp j) high
  have cost := fineCost cp tp lp (by have := test.line;omega : t ≤ n)
    lower price (half_cost j' (unit_small pp j)) (half_cost k' (unit_small pp j))
    (by omega : r ≤ w₀) (unit_pos _ _) (z.trans s') (powers two g s₀)
  have cl := l.classify s np f (unit_large pp) lp ratio ep small (le_refl (offset L w₀)) r
  exact ⟨_,_,_,tp,k,ord,l.network s o ep.le small lim ac cl p test cost ord ff e⟩

lemma coarse_cost (p : 0<N) (large : N ≤ n) (h : n ≤ A₀*m)
    (lo : 8*A₀ ≤ N) (z : 2*B₀*#M ≤ N) (hn : 0<n) :
    4*unitWidth n N ≤ m ∧ B₀*#M*unitWidth n N ≤ n := by
  have t := unit_small p large
  have a : 0<A₀ := Nat.pos_of_mul_pos_right (hn.trans_le h)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ a
    linarith [(Nat.mul_le_mul_right _ lo).trans t]
  exact half_cost (by rw [← mul_assoc];exact z) t

lemma coarse_stage (s : Board n H σ) (o : Barrier H σ M F ε r m u)
    (ep : 0<ε) (small : ε ≤ 1) (lp : 0<L) (ratio : 1 ≤ L*drift ε)
    (pp : 0<Q₀) (hn : 0<n) (two : ∃ j : ℕ, N=2^j)
    (p : 0<N) (large : N ≤ n) (h : n ≤ J₀*m)
    (lo : 8*J₀ ≤ N) (z : 2*auditScale q₀ L*#M ≤ N)
    (plan : Menu N L (auditScale q₀ L) q₀ Q₀ A₀)
    (a : A₀*(r+1+x) ≤ n) (u₀ : u ≤ 40*((r:ℚ)+1+x))
    (f : Fine n N (3*L) Q₀ {range n \ H} D)
    (bad : auditScale q₀ L*#D ≤ n) (ex : auditScale q₀ L*#F ≤ n)
    (mid : auditScale q₀ L*#(middle n N Q₀ H σ) ≤ n) :
    ∃ t b k, 0<t ∧ k ≤ A₀ ∧
      OrderCosts n t r b k q₀ L (unitWidth n Q₀) (2*unitWidth n Q₀) u (offset L (unitWidth n Q₀)) ∧
      ∃ R D, q₀*#D ≤ n ∧ Accounts H σ (unitWidth n Q₀) D R ∧
        Net H σ M F ε r m L b R (label n t) (patches n t M r) := by
  obtain ⟨lim,c⟩ := coarse_cost p large h lo z hn
  obtain ⟨O,P,l,ac,k⟩ := initial_cost s p (unit_large pp) mid ex c bad
  exact plan.solve s o lp p pp hn two ep small ratio lim f a u₀ l ac k
end CycleLengths.Shorten.Cal
