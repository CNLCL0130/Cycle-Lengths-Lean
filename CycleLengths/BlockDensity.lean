import CycleLengths.RefineLine
namespace CycleLengths.Shorten
open Finset Mesh
variable {n N q e u a b y s : ℕ} {S : Finset Row} {T I J E : Row} {f : ℕ → ℕ} {α β ε : ℚ}

def Contrast (T : Row) (f : ℕ → ℕ) (ε α : ℚ) (I : Row) (s : ℕ) :=
  (2 ≤ (4+ε)*α → pi T f ε I ≤ -drift ε*width T f I + 2*s) ∧
  ((4+ε)*α ≤ 2 → drift ε*width T f I ≤ (#(heads T f I):ℚ)-#I + 2*s)

lemma short_contrast (ep : 0<ε) (small : width T f I ≤ s) (α : ℚ) : Contrast T f ε α I s := by
  have w : (width T f I:ℚ) = #I+(#(heads T f I):ℚ) := by simp [width]
  have k := mul_le_mul_of_nonneg_right (ratio ep).2.1 (Nat.cast_nonneg (α:=ℚ) (width T f I))
  have l : (width T f I:ℚ) ≤ s := by exact_mod_cast small
  unfold Contrast pi
  constructor <;> intro _ <;>
    linarith [mul_nonneg ep.le (Nat.cast_nonneg (α:=ℚ) #I),Nat.cast_nonneg (α:=ℚ) #I,
      Nat.cast_nonneg (α:=ℚ) #(heads T f I)]

lemma density_contrast (ep : 0<ε) (small : ε ≤ 1) (l : a ≤ b) (r : b ≤ n)
    (reg : |mean (vertices n T f) (stretch T f a b)-α| ≤ drift ε/3) (s : ℕ) :
    Contrast T f ε α (Ico a b) s := by
  have w : (width T f (Ico a b):ℚ) = #(Ico a b)+(#(heads T f (Ico a b)):ℚ) := by simp [width]
  have k := head_density l r T f
  have m := Nat.cast_nonneg (α:=ℚ) (width T f (Ico a b))
  obtain ⟨d,g⟩ := classify ep small reg
  constructor
  · intro z
    unfold pi
    have h := mul_le_mul_of_nonneg_right (d z) m
    linarith [congrArg (fun x => ε*x) k,Nat.cast_nonneg (α:=ℚ) s]
  intro z
  linarith [mul_le_mul_of_nonneg_right (g z) m,Nat.cast_nonneg (α:=ℚ) s]

theorem block_contrast (ep : 0<ε) (small : ε ≤ 1) (l : a ≤ b) (r : b ≤ n)
    (fine : Fine N q e u S E) (v : vertices n T f ∈ S)
    (acc : 3 ≤ (e:ℚ)*drift ε) (cut : N ≤ u*s)
    (sub : stretch T f a b ⊆ Mesh.block N (label N q) y)
    (good : ¬stretch T f a b ⊆ E) :
    Contrast T f ε (mean (vertices n T f) (Mesh.block N (label N q) y)) (Ico a b) s := by
  by_cases h : width T f (Ico a b) ≤ s
  · exact short_contrast ep h _
  have big : N ≤ u*#(stretch T f a b) := by
    rw [stretch_size l]
    exact cut.trans (Nat.mul_le_mul_left _ (le_of_not_ge h))
  have z := fine _ v _ (sub.trans (filter_subset _ _)) ⟨_,_,rfl⟩ big _ sub good
  apply density_contrast ep small l r _ s
  have p : (0:ℚ)<e := by
    by_contra! w
    linarith [mul_nonpos_of_nonpos_of_nonneg w (ratio ep).1.le]
  apply le_of_mul_le_mul_left _ p
  linarith
end CycleLengths.Shorten
