import CycleLengths.Longer
namespace CycleLengths.Shorten
open Finset Mesh Raise
variable {R A B C : Row} {x y z s t : ℕ}

def dist (R : Row) (x y : ℕ) := #(slide x R \ slide y R)

lemma dist_symm (R : Row) (x y : ℕ) : dist R x y=dist R y x := by
  have v := card_sdiff_add_card_inter (slide x R) (slide y R)
  have u := card_sdiff_add_card_inter (slide y R) (slide x R)
  rw [slide_size] at v
  rw [inter_comm,slide_size] at u
  unfold dist;omega

lemma dist_triangle (R : Row) (x y z : ℕ) : dist R x z ≤ dist R x y+dist R y z := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  obtain ⟨l,g⟩ := mem_sdiff.mp hi
  by_cases h : i ∈ slide y R
  · exact mem_union_right _ (mem_sdiff.mpr ⟨h,g⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨l,h⟩)

lemma slide_add (s x : ℕ) (R : Row) : slide (s+x) R=slide s (slide x R) := by
  simp [slide,image_image,Function.comp_def,Nat.add_assoc]

lemma dist_add (R : Row) (s x y : ℕ) : dist R (s+x) (s+y)=dist R x y := by
  unfold dist
  rw [slide_add,slide_add]
  have e (A B : Row) : slide s A \ slide s B=slide s (A \ B) := by
    ext k
    simp only [mem_sdiff,slide_iff]
    tauto
  rw [e,slide_size]

lemma dist_eq (R : Row) (e : x+t=y+s) : dist R x y=dist R s t := by
  rw [← dist_add R t x y,← dist_add R y s t,Nat.add_comm t x,e,Nat.add_comm t y]

lemma dist_plus (R : Row) (x y s t : ℕ) :
    dist R (x+s) (y+t) ≤ dist R x y+dist R s t := by
  apply (dist_triangle _ _ (y+s) _).trans
  rw [dist_add,Nat.add_comm x s,Nat.add_comm y s,dist_add]

lemma dist_zero (R : Row) (x : ℕ) : dist R x 0=widthLoss R x := by
  have e : slide 0 R=R := by simp [slide]
  rw [dist,e,widthLoss]

lemma double_size (R : Row) (x y : ℕ) :
    #(slide x R ∪ slide y R)=#R+dist R x y := by
  have a := card_union_add_card_inter (slide x R) (slide y R)
  have b := card_sdiff_add_card_inter (slide x R) (slide y R)
  rw [slide_size,slide_size] at a
  rw [slide_size] at b
  unfold dist;omega

/-- A signed sum represents the difference x-y by at most k available changes.
Intermediate sums are not constrained to stay nonnegative. -/
inductive Word (U : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | nil (x) : Word U x x 0
  | unit {x y} (v : U x y) : Word U x y 1
  | rev {x y k} (w : Word U x y k) : Word U y x k
  | plus {x y s t k l} (w : Word U x y k) (v : Word U s t l) : Word U (x+s) (y+t) (k+l)
  | eq {x y s t k} (w : Word U x y k) (e : x+t=y+s) : Word U s t k
  | increase {x y k l} (w : Word U x y k) (le : k ≤ l) : Word U x y l

variable {U : ℕ → ℕ → Prop} {a k l : ℕ}

lemma Word.triangle (u : Word U x y k) (v : Word U y z l) : Word U x z (k+l) :=
  (u.plus v).eq (by omega)

lemma Word.loss (w : Word U x y k) (small : ∀ s t, U s t → a*dist R s t ≤ #R) :
    a*dist R x y ≤ k*#R := by
  induction w with
  | nil => simp [dist]
  | unit v => rw [one_mul];exact small _ _ v
  | rev _ ih => rw [dist_symm];exact ih
  | plus _ _ g h =>
    apply (Nat.mul_le_mul_left a (dist_plus _ _ _ _ _)).trans
    rw [Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add g h
  | eq _ e h => rwa [← dist_eq R e]
  | increase _ le h => exact h.trans (Nat.mul_le_mul_right _ le)
end CycleLengths.Shorten
