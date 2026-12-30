import CycleLengths.BalanceSheet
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


lemma Accounts.arrows (s : Corresponds n T f σ)
    (l : Accounts (tokens T f) σ w D S) (k : room b d*w<2*n) :
    ∃ A ⊆ T, ∃ B ⊆ T, Disjoint A B ∧ #(T \ (A ∪ B)) ≤ #D ∧
      (∀ i ∈ A, lowEnd T f i ∈ S) ∧
      ∀ i ∈ B, room b d*(highEnd T f i-lowEnd T f i)<2*n := by
  let A := T.filter fun i => lowEnd T f i ∈ S
  let B := (T \ A).filter fun i => room b d*(highEnd T f i-lowEnd T f i)<2*n
  have sub : T \ (A ∪ B) ⊆ T := sdiff_subset
  refine ⟨A,filter_subset _ _,B,Subset.trans (filter_subset _ _) sdiff_subset,
    disjoint_sdiff_self_right.mono_right (filter_subset _ _),?_,
    fun _ h => (mem_filter.mp h).2,fun _ h => (mem_filter.mp h).2⟩
  apply card_le_card_of_injOn (lowEnd T f)
  · intro i h
    have t := sub h
    have v := (mem_sdiff.mp h).2
    have a : i ∉ A := fun k => v (mem_union_left _ k)
    have head : onHead T f i ∈ tokens T f := mem_image_of_mem _ t
    have live : lowEnd T f i ∈ activeEnds (tokens T f) σ := by
      rw [s.board.live,lowEnd]
      rcases le_total (location T f i) (onHead T f i) with u|u
      · rw [min_eq_left u,s.forward _ t];exact .inr head
      rw [min_eq_right u];exact .inl head
    rcases l _ live with p|p|p
    · exact p
    · have z : highEnd T f i-lowEnd T f i ≤ w := by
        unfold lowEnd at p ⊢
        unfold highEnd
        rcases le_total (location T f i) (onHead T f i) with u|u
        · rw [min_eq_left u,s.forward _ t,apart] at p;omega
        rw [min_eq_right u,s.back _ t,apart] at p;omega
      exact (v (mem_union_right _ (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨t,a⟩,(Nat.mul_le_mul_left _ z).trans_lt k⟩))).elim
    exact (a (mem_filter.mpr ⟨t,p⟩)).elim
  exact fun _ h _ m => s.arrows.matching.ordered.inj (sub h) (sub m)

theorem OrderCosts.exit (s : Corresponds n T f σ)
    (ord : OrderCosts (2*n) t r b₀ k q₀ L w₀ h₀ u v)
    (o : Barrier (tokens T f) σ M F ε r m u)
    (p : 0<t) (budget : q₀*#D ≤ 2*n)
    (a : Accounts (tokens T f) σ w₀ D S)
    (net : Net (tokens T f) σ M F ε r m L b₀ S (label (2*n) t) pieces) :
    BoxPacking T (lowEnd T f) (highEnd T f) M (2*n) q₀ r k := by
  obtain ⟨A,x,B,y,z,h,l,q⟩ := a.arrows s ord.short
  have fit : S ⊆ range (2*n) := fun _ h => mem_range.mpr (s.board.fits (net.safe _ h).2.1.1)
  have labels := label_count p fit
  apply net.pack s.board o ord.tiny ord.gap s.arrows.matching.ordered x y z l _ _ q ord.size
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.pow_le_pow_left labels 2))) 2).trans ord.groups)
  · have g := (Nat.mul_le_mul_left q₀ h).trans budget
    have w := (Nat.mul_le_mul_left _ (sorting_mono labels)).trans ord.cost
    rw [Nat.mul_add];omega
  · intro i hi
    have ne := s.arrows.matching.avoid _ (x hi) _ (x hi)
    omega
  intro i hi
  rcases le_total (location T f i) (onHead T f i) with m|m
  · rw [min_eq_left m,max_eq_right m,s.forward _ (x hi)]
  rw [min_eq_right m,max_eq_left m,s.back _ (x hi)]
end CycleLengths.Shorten
