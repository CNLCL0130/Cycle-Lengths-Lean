import CycleLengths.CellSamples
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


def paint (S : Row) (σ dest₀ : ℕ → ℕ) (c : ℕ) := S.filter fun i => dest₀ (σ i)=c

def pigment (H S : Row) (σ dest₀ : ℕ → ℕ) (N : ℕ) :=
  insert H ((range N).image (paint S σ dest₀))

lemma pigment_bound (H S σ dest₀ N) : #(pigment H S σ dest₀ N) ≤ N+1 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (card_range N).le))

lemma paint_sub (k : R ⊆ S) (σ dest₀ c) :
    paint R σ dest₀ c ⊆ paint S σ dest₀ c ∧
    paint S σ dest₀ c \ paint R σ dest₀ c ⊆ S \ R := by
  refine ⟨filter_subset_filter _ k,?_⟩
  intro i h
  obtain ⟨l,p⟩ := mem_sdiff.mp h
  obtain ⟨a,b⟩ := mem_filter.mp l
  exact mem_sdiff.mpr ⟨a,fun m => p (mem_filter.mpr ⟨m,b⟩)⟩

def Indexed (X S : Row) (tag : ℕ → ℕ) (a : ℕ) :=
  ∀ i ∈ S, i ∈ X ↔ tag i=a

lemma Zoning.to_color (z : Zoning H σ M F r m S tag dest₀ pieces big)
    (k : Indexed X S tag a) (i : x ∈ X ∩ paint S σ dest₀ c) :
    castsTo H F σ (pieces a) (big c) x :=
  z.cast (mem_filter.mp (mem_inter.mp i).2).1
    ((k _ (mem_filter.mp (mem_inter.mp i).2).1).mp (mem_inter.mp i).1)
    (mem_filter.mp (mem_inter.mp i).2).2

lemma Zoning.color_far (z : Zoning H σ M F r m S tag dest₀ pieces big)
    (k : Indexed X S tag a) (i : x ∈ X ∩ paint S σ dest₀ c) :
    remote r (pieces a) (big c) := by
  obtain ⟨l,v⟩ := mem_inter.mp i
  obtain ⟨t,rfl⟩ := mem_filter.mp v
  rw [← (k _ t).mp l]
  exact (z.far _ _ (z.safe _ t).2.2).sub (z.home _ t).2 (Subset.refl _)

lemma Zoning.tint (z : Zoning H σ M F r m S tag dest₀ pieces big)
    (k : Indexed X S tag a) (i : x ∈ X ∩ paint S σ dest₀ c) :
    σ x ∉ X ∩ paint S σ dest₀ c :=
  fun h => disjoint_left.mp (z.color_far k i).dis (z.to_color k h).1 (z.to_color k i).2.1

lemma Zoning.targets (z : Zoning H σ M F r m S tag dest₀ pieces big)
    (d : DenseSide H ε L v (part S dest₀ c)) (X) :
    DenseSide H ε L v ((X ∩ paint S σ dest₀ c).image σ) := by
  have sub : (X ∩ paint S σ dest₀ c).image σ ⊆ part S dest₀ c := by
    intro i h
    obtain ⟨j,k,rfl⟩ := mem_image.mp h
    obtain ⟨l,m⟩ := mem_filter.mp (mem_inter.mp k).2
    exact mem_filter.mpr ⟨(z.safe _ l).1,m⟩
  exact fun _ h _ k => d _ (sub h) _ (sub k)

lemma discipline_after (p : 0<C) (m : 0<h) (s : A ⊆ B) (gap : 2*C*#(B \ A) ≤ h)
    (f : ∀ i ∈ G, ∀ J ⊆ X, i ∈ J → Interval J → h ≤ #J →
      (2*(C:ℚ))*|mean B J-mean B X| ≤ 1) : Disciplined X A G h (1/C) := by
  intro i l J t v e z
  obtain ⟨a,b⟩ := mean_gap (m.trans_le z) s (gap.trans z)
  obtain ⟨c,d⟩ := mean_gap (m.trans_le (z.trans (card_le_card t))) s (gap.trans (z.trans (card_le_card t)))
  have lp : (0:ℚ) < C := Nat.cast_pos.mpr p
  have r := f _ l _ t v e z
  have u := mul_le_mul_of_nonneg_left (le_abs_self (mean B J-mean B X)) (by positivity : (0:ℚ) ≤ 2*C)
  have w := mul_le_mul_of_nonneg_left (neg_le_abs (mean B J-mean B X)) (by positivity : (0:ℚ) ≤ 2*C)
  apply (le_div_iff₀ lp).mpr
  rw [← abs_of_pos lp,← abs_mul,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left a lp.le,mul_le_mul_of_nonneg_left c lp.le]

lemma local_colors {Q₁ : ℕ} {T' : Finset Row}
    (p : 0<C) (hp : 0<h) (bound : n ≤ Q₁*h)
    (fine : Fine n t (2*C) Q₁ T' P) (k : B ∈ T') (s : A ⊆ B) (gap : 2*C*#(B \ A) ≤ h) (a) :
    let X := Mesh.block n (label n t) a
    Disciplined X A (X \ P) h (1/C) := by
  intro X
  apply discipline_after (B:=B) p hp s gap
  intro i hi J sub l e z
  have w := fine _ k _ (sub.trans (filter_subset _ _)) e (bound.trans (Nat.mul_le_mul_left _ z))
    a sub (fun b => (mem_sdiff.mp hi).2 (b l))
  push_cast at w
  exact w
end CycleLengths.Shorten
