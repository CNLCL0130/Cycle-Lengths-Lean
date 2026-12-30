import CycleLengths.PoolBound
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {P R : Row} {big : ℕ → Row} {dest₀ : ℕ → ℕ} {dense : ℕ → Prop}

variable {K E : ℚ}
open scoped Classical


structure Bracket (A : Row) (σ : ℕ → ℕ) (r w x j a b : ℕ) : Prop where
  left : a ∈ A
  right : b ∈ A
  before : a+r < x
  after : x+r < b
  lo : x ≤ a+w
  hi : b ≤ x+w
  separated : r < apart (σ a) (σ b)
  lower : apart (σ a) j ≤ w
  upper : apart (σ b) j ≤ w

def flanked (A : Row) (σ : ℕ → ℕ) (r w x : ℕ) :=
  ∃ j a b, Bracket A σ r w x j a b

lemma Bracket.close (v : Bracket A σ r w x j a b) : #(band (σ a) (σ b)) ≤ 2*w+1 := by
  rw [band_size]
  have h := v.lower
  have g := v.upper
  unfold apart at *
  omega

lemma Board.debt_adjust (s : Board n H σ) (ep : 0 ≤ ε) (small : ε ≤ 1)
    (lo : -u ≤ debt H σ ε X) (a : X \ Y ⊆ I ∪ J) (b : Y \ X ⊆ I)
    (c : #I ≤ 2*w+1) (d : #J ≤ 2*w+1) :
    -(u+10*w+5) ≤ debt H σ ε Y := by
  have x : (#(X \ Y):ℚ) ≤ 2*(2*(w:ℚ)+1) := by
    exact_mod_cast (card_le_card a).trans ((card_union_le _ _).trans (by omega : #I+#J ≤ 2*(2*w+1)))
  have y : (#(Y \ X):ℚ) ≤ 2*(w:ℚ)+1 := by exact_mod_cast (card_le_card b).trans c
  linarith [s.debt_extra ep small X Y]

lemma Barrier.flank_right (s : Board n H σ) (o : Barrier H σ M F ε r m u)
    (ep : 0 ≤ ε) (small : ε ≤ 1) (sx : Patch M m X) (sy : Patch M m Y)
    (sz : Patch M m Z) (phase : follows r X Y Z)
    (az : ∀ i ∈ A, castsTo H F σ X Z i)
    (xy : castsTo H F σ X Y x) (yy : castsTo H F σ X Y y)
    (l : x+2*w<y) (e : σ y+r<σ x) (fl : flanked A σ r w y) :
    -(u+10*w+5) ≤ debt H σ ε (Icc x y ∪ band (σ x) (σ y)) := by
  obtain ⟨j,a,b,h⟩ := fl
  have p := h.before
  have q := h.after
  have f := h.lo
  have g := h.hi
  have t := o.ab sx sy sz phase xy yy (az _ h.left) (az _ h.right)
    (by omega) (by unfold apart;omega) h.separated (.inl (by omega))
  apply s.debt_adjust ep small t _ _ (disk_size w y) h.close
  · intro i hi
    simp only [mem_sdiff,fourSpans,mem_union,mem_Icc,band_mem,disk_mem] at hi ⊢
    omega
  intro i hi
  simp only [mem_sdiff,fourSpans,mem_union,mem_Icc,band_mem,disk_mem] at hi ⊢
  omega

lemma Barrier.flank_left (s : Board n H σ) (o : Barrier H σ M F ε r m u)
    (ep : 0 ≤ ε) (small : ε ≤ 1) (sx : Patch M m X) (sy : Patch M m Y)
    (sz : Patch M m Z) (phase : follows r X Z Y)
    (az : ∀ i ∈ A, castsTo H F σ X Z i)
    (xy : castsTo H F σ X Y x) (yy : castsTo H F σ X Y y)
    (l : x+2*w<y) (e : σ y+r<σ x) (fl : flanked A σ r w x) :
    -(u+10*w+5) ≤ debt H σ ε (Icc x y ∪ band (σ x) (σ y)) := by
  obtain ⟨j,a,b,h⟩ := fl
  have p := h.before
  have q := h.after
  have f := h.lo
  have g := h.hi
  have t := o.ab sx sz sy phase (az _ h.left) (az _ h.right) xy yy
    (by omega) h.separated (by unfold apart;omega) (.inr (by omega))
  apply s.debt_adjust ep small t _ _ (disk_size w x) h.close
  · intro i hi
    simp only [mem_sdiff,fourSpans,mem_union,mem_Icc,band_mem,disk_mem] at hi ⊢
    omega
  intro i hi
  simp only [mem_sdiff,fourSpans,mem_union,mem_Icc,band_mem,disk_mem] at hi ⊢
  omega

def Protected (H : Row) (σ : ℕ → ℕ) (ε : ℚ) (w : ℕ) (u : ℚ) (S : Row) :=
  ∀ x ∈ S, ∀ y ∈ S, x+2*w<y → 2*w<apart (σ x) (σ y) →
    -(u+10*w+5) ≤ debt H σ ε (Icc x y ∪ band (σ x) (σ y))

theorem Barrier.protect (s : Board n H σ) (o : Barrier H σ M F ε r m u)
    (ep : 0 ≤ ε) (small : ε ≤ 1) (sx : Patch M m X) (sy : Patch M m Y)
    (sz : Patch M m Z) (xy : remote r X Y) (xz : remote r X Z) (yz : remote r Y Z)
    (az : ∀ i ∈ A, castsTo H F σ X Z i) (by' : ∀ i ∈ B, castsTo H F σ X Y i)
    (gap : r ≤ w) (fl : ∀ x ∈ B, flanked A σ r w x) :
    Protected H σ ε w u B := by
  intro x hx y hy l k
  unfold apart at k
  by_cases e : σ x+r<σ y
  · exact le_trans (by linarith [Nat.cast_nonneg (α:=ℚ) w] : -(u+10*w+5) ≤ -u)
      (o.rise s sx sy xy (by' _ hx) (by' _ hy) (by omega) e)
  rcases cyclic_order xy xz yz with a|a
  · exact o.flank_right s ep small sx sy sz a az (by' _ hx) (by' _ hy) l (by omega) (fl _ hy)
  exact o.flank_left s ep small sx sy sz a az (by' _ hx) (by' _ hy) l (by omega) (fl _ hx)
end CycleLengths.Shorten
