import CycleLengths.RemoveDense
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}

structure Patch (M : Row) (m : ℕ) (X : Row) : Prop where
  convex : Solid X
  small : 4*#X ≤ m
  clear : Disjoint X M

def precedes (r : ℕ) (X Y : Row) := ∀ x ∈ X, ∀ y ∈ Y, x+r<y
def remote (r : ℕ) (X Y : Row) := precedes r X Y ∨ precedes r Y X
def follows (r : ℕ) (X Y Z : Row) :=
  (precedes r X Y ∧ precedes r Y Z) ∨
  (precedes r Y Z ∧ precedes r Z X) ∨ (precedes r Z X ∧ precedes r X Y)

lemma precedes.dis (p : precedes r X Y) : Disjoint X Y :=
  disjoint_left.mpr fun i a b => by have := p _ a _ b;omega

lemma precedes.sub (p : precedes r X Y) (a : A ⊆ X) (b : B ⊆ Y) : precedes r A B :=
  fun _ m _ l => p _ (a m) _ (b l)

lemma remote.dis (p : remote r X Y) : Disjoint X Y :=
  p.elim precedes.dis (fun e => e.dis.symm)
lemma remote.symm (p : remote r X Y) : remote r Y X := Or.symm p
lemma remote.sub (p : remote r X Y) (a : A ⊆ X) (b : B ⊆ Y) : remote r A B :=
  p.imp (fun e => e.sub a b) (fun e => e.sub b a)
lemma remote.gap (p : remote r X Y) (a : x ∈ X) (b : y ∈ Y) : r<apart x y := by
  unfold apart
  rcases p with l|l
  · have := l _ a _ b;omega
  have := l _ b _ a;omega

lemma cyclic_order (a : remote r X Y) (b : remote r X Z) (c : remote r Y Z) :
    follows r X Y Z ∨ follows r X Z Y := by
  unfold follows
  unfold remote at *
  tauto

lemma follows.chain (o : follows r X Y Z) (a₁ : a ∈ X) (d₁ : d ∈ X) (e₁ : e ∈ Y)
    (k₁ : k ∈ Y) (g₁ : g ∈ Z) (h₁ : h ∈ Z) : Cyclic3 r a d e k g h := by
  rcases o with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact .inl ⟨x _ d₁ _ e₁,y _ k₁ _ g₁⟩
  · exact .inr (.inl ⟨x _ k₁ _ g₁,y _ h₁ _ a₁⟩)
  exact .inr (.inr ⟨x _ h₁ _ a₁,y _ d₁ _ e₁⟩)

def castsTo (H F : Row) (σ : ℕ → ℕ) (X Y : Row) (x : ℕ) :=
  x ∈ X ∧ σ x ∈ Y ∧ coupled H F σ x (σ x)

lemma castsTo.reverse (s : Board n H σ) (c : castsTo H F σ X Y x) :
    castsTo H F σ Y X (σ x) := by
  unfold castsTo
  rw [s.inv]
  exact ⟨c.2.1,c.1,coupled.symm s c.2.2⟩

lemma Patch.clean (a : Patch M m X) (i : x ∈ X) (j : y ∈ X) : Disjoint (Icc x y) M :=
  a.clear.mono_left (a.convex _ i _ j)

lemma Patch.sub (z : Patch M m X) (s : Y ⊆ X) (l : Solid Y) : Patch M m Y :=
  ⟨l,(Nat.mul_le_mul_left _ (card_le_card s)).trans z.small,z.clear.mono_left s⟩

lemma Barrier.rise (s : Board n H σ) (o : Barrier H σ M F ε r m u)
    (a : Patch M m X) (b : Patch M m Y) (e : remote r X Y)
    (p : castsTo H F σ X Y x) (q : castsTo H F σ X Y y)
    (l : x+r<y) (t : σ x+r<σ y) :
    -u ≤ debt H σ ε (Icc x y ∪ band (σ x) (σ y)) := by
  have w := a.clean p.1 q.1
  have z := b.clean p.2.1 q.2.1
  have h := (card_union_le (Icc x y) (Icc (σ x) (σ y))).trans
    (Nat.add_le_add (card_le_card (a.convex _ p.1 _ q.1)) (card_le_card (b.convex _ p.2.1 _ q.2.1)))
  have := a.small
  have := b.small
  rw [band_oriented (show σ x ≤ σ y by omega)]
  rcases e with v|v
  · exact o.cross l (v _ q.1 _ p.2.1) t w z p.2.2 q.2.2 (by omega)
  rw [union_comm] at h ⊢
  exact o.cross t (v _ q.2.1 _ p.1) l z w (coupled.symm s p.2.2) (coupled.symm s q.2.2) (by omega)

lemma Barrier.reverse (s : Board n H σ) (o : Barrier H σ M F ε r m u)
    (a : Patch M m X) (c : Patch M m Y) (e : remote r X Y)
    (p : castsTo H F σ X Y x) (q : castsTo H F σ X Y y)
    (small : 4*L*u < b) (gap : r<b) (l : x+b ≤ y) (t : b ≤ apart (σ x) (σ y))
    (bad : negative H σ ε L b x y) : σ y+b ≤ σ x := by
  by_contra! h
  unfold apart at t
  have z := o.rise s a c e p q (by omega) (by omega)
  unfold negative at bad
  rw [band_oriented (show x ≤ y by omega)] at bad
  linarith [mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 4*L)]
end CycleLengths.Shorten
