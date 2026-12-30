import CycleLengths.SupplyWindows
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

variable {col : ℕ → Row}

structure Sample (H X G : Row) (col : ℕ → Row) (σ : ℕ → ℕ) (C N r w : ℕ) : Prop where
  head : Disciplined X H G w (1/C)
  color : ∀ c<N, Disciplined X (col c) G w (1/C)
  supply : ∀ c<N, activeColor C X (col c) → Available (X ∩ col c) σ r w C G

def sideLoss (N C Q r h : ℕ) := h+N*(3*C*fringeCost Q r h)

lemma Board.sample (s : Board n H σ) (p : 0<C) (q : 0<Q)
    (width : unitWidth n Q+h ≤ w)
    (z : 0 < #X) (fit : X ⊆ range n) (solid : Solid X)
    (live : ∀ c<N, X ∩ col c ⊆ activeEnds H σ)
    (outer : ∀ c<N, ∀ i ∈ X ∩ col c, σ i ∉ X ∩ col c)
    (hh : Disciplined X H (X \ P) h (1/C))
    (cc : ∀ c<N, Disciplined X (col c) (X \ P) h (1/C)) :
    ∃ G ⊆ X, #(X \ G) ≤ #(X ∩ P)+sideLoss N C Q r h ∧ Sample H X G col σ C N r w := by
  have aux (c) (hc : c<N) : ∃ U W : Row, #W ≤ 3*C*fringeCost Q r h ∧
      (∀ i ∈ X ∩ col c, i ∉ U → Bordered (X ∩ col c) σ r w h i) ∧
      ∀ i ∉ W, ∀ y<n, C*#(Icc i y ∩ U) ≤ #(Icc i y) := by
    obtain ⟨D,k,v⟩ := s.border (r:=r) q (live c hc) (outer c hc) width
    obtain ⟨W,d,g⟩ := discard_high n C D
    exact ⟨D,W,d.trans (Nat.mul_le_mul_left _ k),v,g⟩
  choose! U W size fr ok using aux
  let B := endZone X h ∪ (range N).biUnion W
  let G := (X \ P) \ B
  have cost : #B ≤ sideLoss N C Q r h := by
    have t := card_biUnion_le_card_mul (range N) W (3*C*fringeCost Q r h)
      (fun i hi => size i (mem_range.mp hi))
    rw [card_range] at t
    exact (card_union_le _ _).trans (Nat.add_le_add (solid.margin h) t)
  have sub : G ⊆ X \ P := sdiff_subset
  have room (i) (hi : i ∈ G) : Icc i (i+h) ⊆ X := by
    have a := (mem_sdiff.mp (sub hi)).1
    apply solid _ a
    by_contra k
    exact (mem_sdiff.mp hi).2 (mem_union_left _ (mem_filter.mpr ⟨a,k⟩))
  have down (A) (a : Disciplined X A (X \ P) h (1/C)) : Disciplined X A G w (1/C) :=
    fun _ i _ j k t r => a _ (sub i) _ j k t (by omega)
  refine ⟨G,Subset.trans sub sdiff_subset,?_,down _ hh,fun c l => down _ (cc c l),?_⟩
  · have b : X \ G ⊆ X ∩ P ∪ B := by
      intro i hi
      simp only [G,mem_sdiff,mem_inter,mem_union] at *
      tauto
    exact (card_le_card b).trans ((card_union_le _ _).trans (Nat.add_le_add_left cost _))
  intro c l a
  apply supply_windows s p z fit a ((cc _ l).sub sub) room _ (fr _ l)
  intro i hi
  have b : i ∉ W c := fun m => (mem_sdiff.mp hi).2
    (mem_union_right _ (mem_biUnion.mpr ⟨c,mem_range.mpr l,m⟩))
  exact ok c l _ b _ (mem_range.mp (fit (room _ hi (mem_Icc.mpr (by omega)))))

lemma mean_gap (p : 0 < #I) (l : A ⊆ B) (c : 2*C*#(B \ A) ≤ #I) :
    mean A I ≤ mean B I ∧ (2*(C:ℚ))*(mean B I-mean A I) ≤ 1 := by
  have t : (0:ℚ) < #I := Nat.cast_pos.mpr p
  constructor
  · apply le_of_mul_le_mul_right _ t
    rw [Raise.card_mean,Raise.card_mean]
    exact Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) l))
  apply le_of_mul_le_mul_right _ t
  rw [mul_assoc,sub_mul,Raise.card_mean,Raise.card_mean,one_mul]
  have s : I ∩ B ⊆ I ∩ A ∪ (B \ A) := by
    intro i h
    simp only [mem_inter,mem_union,mem_sdiff] at *
    tauto
  have v : (#(I ∩ B):ℚ) ≤ #(I ∩ A)+#(B \ A) := by
    exact_mod_cast (card_le_card s).trans (card_union_le _ _)
  have u : 2*(C:ℚ)*#(B \ A) ≤ #I := by exact_mod_cast c
  linarith [mul_le_mul_of_nonneg_left v (by positivity : (0:ℚ) ≤ 2*C)]
end CycleLengths.Shorten
