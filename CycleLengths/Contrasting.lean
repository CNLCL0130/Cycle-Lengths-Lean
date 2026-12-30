import CycleLengths.LongEnds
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


def dark (n N : ℕ) (H : Row) (ε : ℚ) (c : ℕ) :=
  2 ≤ (4+ε)*mean (range n \ H) (tileAt n N c)

lemma nonhead_density (sub : I ⊆ range n) (H) : mean (range n \ H) I * #I = #(I \ H) := by
  rw [Raise.card_mean]
  have eq : I ∩ (range n \ H) = I \ H := by
    ext i
    rw [mem_inter,mem_sdiff,mem_sdiff]
    exact ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,sub a,h⟩⟩
  rw [eq]

lemma visible (f : Fine n N (3*L) Q {(range n \ H)} D) (cut : n ≤ Q*w)
    (p : 0<L) (ratio : 1 ≤ L*drift ε) (ep : 0 < ε) (small : ε ≤ 1)
    (v₀ : 2*(L:ℚ)*w ≤ v)
    (sub : I ⊆ tileAt n N c) (int : Interval I) (k : ¬I ⊆ D) :
    (dark n N H ε c → L*pressure H ε I ≤ -(#I:ℚ)+v) ∧
    (¬dark n N H ε c → (#I:ℚ) ≤ L*balance H I+v) := by
  have l : (1:ℚ) ≤ L := by exact_mod_cast p
  have z : (0:ℚ) ≤ L := Nat.cast_nonneg _
  have a := Nat.cast_nonneg (α:=ℚ) #I
  have b := Nat.cast_nonneg (α:=ℚ) #(I \ H)
  have u : (#(I \ H):ℚ) ≤ #I := Nat.cast_le.mpr (card_le_card sdiff_subset)
  rw [pressure_eq,balance_eq]
  by_cases e : #I ≤ w
  · have h : (#I:ℚ) ≤ w := Nat.cast_le.mpr e
    have x := mul_le_mul_of_nonneg_left h z
    have y := mul_le_mul_of_nonneg_right l a
    constructor <;> intro _ <;>
      linarith [mul_le_mul_of_nonneg_left u z,mul_nonneg z b,mul_nonneg z (mul_nonneg ep.le b)]
  have fit : I ⊆ range n := sub.trans (filter_subset _ _)
  have fine := f _ (mem_singleton_self _) _ fit int
    (cut.trans (Nat.mul_le_mul_left _ (le_of_not_ge e))) _ sub k
  push_cast at fine
  have r : |mean (range n \ H) I-mean (range n \ H) (tileAt n N c)| ≤ drift ε/3 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<3*L)
    linarith
  obtain ⟨dense,sparse⟩ := classify ep small r
  have eq := nonhead_density fit H
  have vv : 0 ≤ v := le_trans (by positivity) v₀
  have m := mul_le_mul_of_nonneg_right ratio a
  constructor
  · intro h
    have g := mul_le_mul_of_nonneg_right (dense h) a
    rw [sub_mul,one_mul,mul_assoc,eq] at g
    linarith [mul_le_mul_of_nonneg_left g z]
  intro h
  have g := mul_le_mul_of_nonneg_right (sparse (le_of_not_ge h)) a
  rw [sub_mul,one_mul,mul_assoc,eq] at g
  linarith [mul_le_mul_of_nonneg_left g z]

lemma LongEnds.classify (l : LongEnds n N H σ M F D O) (s : Board n H σ)
    (p : 0<N) (f : Fine n N (3*L) Q {(range n \ H)} D) (cut : n ≤ Q*w)
    (pos : 0<L) (ratio : 1 ≤ L*drift ε) (ep : 0 < ε) (small : ε ≤ 1)
    (v₀ : 2*(L:ℚ)*w ≤ v) (r) :
    Classified H O (label n N) (patches n N M r) (dark n N H ε) ε L v := by
  have inTile {c i} (h : i ∈ part O (label n N) c) : i ∈ tileAt n N c :=
    mem_filter.mpr ⟨mem_range.mpr (s.fits (l.safe _ (mem_filter.mp h).1).2.1.1),(mem_filter.mp h).2⟩
  constructor
  · intro c hc x hx y hy
    have k := band_sub (tile_convex p _ _) (inTile hx) (inTile hy)
    exact (visible f cut pos ratio ep small v₀ k (inclusive _ _)
      (fun a => l.good _ (mem_filter.mp hx).1 (a (band_left _ _)))).1 hc
  intro c hc I sub int g
  obtain ⟨i,m⟩ := g
  obtain ⟨a,b⟩ := mem_inter.mp m
  exact (visible f cut pos ratio ep small v₀ (sub.trans (buff_sub _ _ _)) int
    (fun e => l.good _ (mem_filter.mp b).1 (e a))).2 hc
end CycleLengths.Shorten
