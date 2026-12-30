import CycleLengths.FlankSupply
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


def activeColor (C : ℕ) (X A : Row) := 4*#X ≤ C*#(X ∩ A)

lemma activeColor.density (z : 0 < #X) (a : activeColor C X A) :
    (4:ℚ) ≤ C*mean A X := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr z : (0:ℚ) < #X)
  rw [mul_assoc,Raise.card_mean]
  unfold activeColor at a
  exact_mod_cast a

lemma Disciplined.window (p : 0<C) (z : 0 < #X) (a : activeColor C X A)
    (g : Disciplined X A G h (1/C)) (i : x ∈ G)
    (sub : J ⊆ X) (int : Interval J) (k : x ∈ J) (size : h ≤ #J) :
    3*#J ≤ C*#(J ∩ A) := by
  have w := (abs_le.mp (g x i J sub k int size)).1
  have l : (0:ℚ)<C := Nat.cast_pos.mpr p
  have m : (3:ℚ) ≤ C*mean A J := by
    have u := mul_le_mul_of_nonneg_left w l.le
    rw [mul_neg,mul_div_cancel₀ _ l.ne'] at u
    linarith [a.density z]
  have t := mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℚ) #J)
  rw [mul_assoc,Raise.card_mean] at t
  exact_mod_cast t

def Tolerant (G D : Row) (C h : ℕ) :=
  ∀ i ∈ G, C*#(Icc i (i+h) ∩ D) ≤ #(Icc i (i+h))

lemma find_in_window (dense : 3*#J ≤ C*#(J ∩ A)) (pos : 0 < #J)
    (l : C*#(J ∩ D) ≤ #J) (q : C*#(J ∩ U) ≤ #J) :
    ∃ i ∈ J, i ∈ A ∧ i ∉ D ∧ i ∉ U := by
  by_contra! b
  have sub : J ∩ A ⊆ (J ∩ D) ∪ (J ∩ U) := by
    intro i hi
    obtain ⟨a,c⟩ := mem_inter.mp hi
    exact mem_union.mpr (if k : i ∈ D then .inl (mem_inter.mpr ⟨a,k⟩)
      else .inr (mem_inter.mpr ⟨a,b i a c k⟩))
  have t := Nat.mul_le_mul_left C ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.mul_add] at t
  omega

lemma supply_windows (s : Board n H σ) (p : 0<C) (z : 0 < #X) (fit : X ⊆ range n)
    (a : activeColor C X A) (g : Disciplined X A G h (1/C))
    (room : ∀ i ∈ G, Icc i (i+h) ⊆ X)
    (ok : Tolerant G D C h) (fr : ∀ i ∈ X ∩ A, i ∉ D → Bordered (X ∩ A) σ r w h i) :
    Available (X ∩ A) σ r w C G := by
  intro U
  obtain ⟨W,k,gap⟩ := discard_high n C (U.image σ)
  refine ⟨W,k.trans (Nat.mul_le_mul_left _ card_image_le),?_⟩
  intro x hx ne
  have fit' := room x hx
  have m : x ∈ Icc x (x+h) := mem_Icc.mpr (by omega)
  have t : x+h < n := mem_range.mp (fit (fit' (mem_Icc.mpr (by omega))))
  have l := g.window p z a hx fit' (inclusive _ _) m (by rw [Nat.card_Icc];omega)
  obtain ⟨i,u,b,c,d⟩ := find_in_window l (card_pos.mpr ⟨_,m⟩) (ok _ hx) (gap _ ne _ t)
  obtain ⟨f,e⟩ := mem_Icc.mp u
  exact ⟨σ i,fun v => d (mem_image.mpr ⟨_,v,s.inv _⟩),fr _ (mem_inter.mpr ⟨fit' u,b⟩) c _ f e⟩

def endZone (X : Row) (h : ℕ) := X.filter fun i => i+h ∉ X

lemma Solid.margin (x : Solid X) (h) : #(endZone X h) ≤ h := by
  rcases X.eq_empty_or_nonempty with l|l
  · simp [l,endZone]
  let y := X.max' l
  have sub : endZone X h ⊆ Icc (y+1-h) y := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have g : i ≤ y := X.le_max' _ a
    have z : y < i+h := by
      by_contra! p
      exact b (x _ a _ (X.max'_mem l) (mem_Icc.mpr ⟨by omega,p⟩))
    rw [mem_Icc];omega
  exact (card_le_card sub).trans (by rw [Nat.card_Icc];omega)
end CycleLengths.Shorten
