import CycleLengths.ScaleOrder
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


def accuracy (B₀ N L : ℕ) := 8*B₀*N+12*B₀*L+1

def Menu (N L B₀ q₀ Q₀ K : ℕ) :=
  let C := accuracy B₀ N L
  Q₀ ≤ K ∧
  ∀ n, 0<n → ∀ (S : Finset Row), #S ≤ N+1 →
    ∃ t : ℕ, N<t ∧ (∃ j : ℕ, t=2^j) ∧ slots q₀ t ≤ K ∧
      threshold N C L t B₀ q₀ ≤ Q₀ ∧ Q₀*(4*C*t+40) ≤ K ∧
      ∃ U : Row, 4*B₀*(2*resolution C L)*#U ≤ n ∧ Fine n t (2*C) (gauge N C L t) S U

lemma menu (N L B₀ q₀ : ℕ) : ∃ Q₀ K, 0<Q₀ ∧ Menu N L B₀ q₀ Q₀ K := by
  let C := accuracy B₀ N L
  have cp : 0<C := by unfold C accuracy;omega
  let d := 4*B₀*(2*resolution C L)
  let cut := fun t => max 1 (gauge N C L t)
  obtain ⟨T,l,h⟩ := lemma3_7 (2*C) d N (N+1) cut (fun t => by unfold cut;omega)
  let Q₀ := T.sup (fun t => threshold N C L t B₀ q₀)+1
  let K := Q₀+T.sup (slots q₀)+T.sup (fun t => Q₀*(4*C*t+40))
  refine ⟨Q₀,K,Nat.succ_pos _,by unfold K;omega,?_⟩
  intro n hn S hs
  obtain ⟨t,i,e⟩ := h n hn S hs
  obtain ⟨b,z⟩ := l t i
  have k := (Nat.zero_le N).trans_lt b
  have p := (scale_pos cp L k).trans_le (gauge_size N C L t)
  have eq : cut t=gauge N C L t := max_eq_right p
  rw [eq] at e
  have x : threshold N C L t B₀ q₀ < Q₀ :=
    Nat.lt_succ_of_le (le_sup (f:=fun t => threshold N C L t B₀ q₀) i)
  have y := le_sup (f:=slots q₀) i
  have w := le_sup (f:=fun t => Q₀*(4*C*t+40)) i
  exact ⟨t,b,z,by unfold K;omega,x.le,w.trans (Nat.le_add_left _ _),_,e,fine _ _ _ _ _⟩

lemma powers (a : ∃ j : ℕ, N=2^j) (b : ∃ j : ℕ, t=2^j) (l : N<t) : N ∣ t := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  apply Nat.pow_dvd_pow
  by_contra! k
  exact not_le.mpr l (Nat.pow_le_pow_right (by decide) k.le)

lemma widths (p : 0<Q₀) (h : Q₀*(4*C*t+40) ≤ A₀)
    (e : A₀*(r+1+x) ≤ n) :
    4*C*t*r ≤ unitWidth n Q₀ ∧ 40*(r+1+x) ≤ unitWidth n Q₀ ∧ Q₀ ≤ n := by
  have u := unit_large (n:=n) p
  have b : A₀ ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by omega)) e
  have w := Nat.le_of_mul_le_mul_left (show Q₀*((4*C*t+40)*(r+1+x)) ≤ Q₀*unitWidth n Q₀ by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ h).trans (e.trans u)) p
  have a : 40*(r+1+x) ≤ unitWidth n Q₀ := (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans w
  exact ⟨(Nat.mul_le_mul (Nat.le_add_right _ _) (by omega : r ≤ r+1+x)).trans w,a,
    (Nat.le_mul_of_pos_right _ (by omega)).trans (h.trans b)⟩

lemma driftFactor (ep : 0<ε) : ∃ L : ℕ, 0<L ∧ 1 ≤ L*drift ε := by
  let a := drift ε
  have p : 0<a := (ratio ep).1
  have l : 0<a.den := a.den_pos
  have h := (div_eq_iff (Nat.cast_ne_zero.mpr l.ne' : (a.den:ℚ) ≠ 0)).mp a.num_div_den
  have x : (0:ℚ)<a.num := h.symm ▸ mul_pos p (Nat.cast_pos.mpr l)
  have t : (0:ℤ)<a.num := by exact_mod_cast x
  refine ⟨a.den,l,?_⟩
  change 1 ≤ (a.den:ℚ)*a
  rw [mul_comm,← h]
  exact_mod_cast (show 1 ≤ a.num by omega)
end CycleLengths.Shorten.Cal
