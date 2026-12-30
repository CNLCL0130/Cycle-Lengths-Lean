import CycleLengths.UsedCuts
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι κ : Type*} {S A : Finset ι} {X Y : ι → ℕ} {r b : ℕ} {C : ι → κ}
  {D : Row} {O : κ → Bool} {o : Bool} {i j u v : ι}

theorem total_squares [DecidableEq κ] (x : SingleAt S C X D) (y : SingleAt S C Y D)
    (h : Split S C X Y O D r) :
    #(S.image (square C X Y D)) ≤ 2*#D+#(S.image C) := by
  let K := S.image C
  let g := fun c => (part S C c).image (square C X Y D)
  have sub : S.image (square C X Y D) ⊆ K.biUnion g := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_biUnion.mpr ⟨C i,mem_image_of_mem _ hi,
      mem_image_of_mem _ (show i ∈ part S C (C i) from mem_filter.mpr ⟨hi,rfl⟩)⟩
  have v := (card_le_card sub).trans (card_biUnion_le)
  have m := v.trans (sum_le_sum (fun c _ => local_squares h c))
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at m
  have p := used_count x K
  have q := used_count y K
  change _ ≤ 2*#D+#K
  omega

def leftSquare (o : Bool) (p q : κ × ℕ × ℕ) :=
  p.2.1 < q.2.1 ∨ (p.2.1=q.2.1 ∧ earlier o p.2.2 q.2.2)

lemma square_cases {p q : κ × ℕ × ℕ} (e : p.1=q.1) (ne : p≠q) (o : Bool) :
    leftSquare o p q ∨ leftSquare o q p := by
  have u : p.2.1 ≠ q.2.1 ∨ p.2.2 ≠ q.2.2 := by
    by_contra! w
    exact ne (Prod.ext e (Prod.ext w.1 w.2))
  unfold leftSquare earlier
  cases o <;> simp only [if_true,if_false,Bool.false_eq_true] <;> omega

theorem square_spans (h : margins S X Y D (b+r))
    (x : Split S C X Y O D r) (y : Split S C Y X O D r)
    (hi : i ∈ S) (hj : j ∈ S) (e : C i=C j)
    (l : leftSquare (O (C i)) (square C X Y D i) (square C X Y D j)) :
    X i+r<X j ∧ lead (O (C i)) r (Y i) (Y j) := by
  have g : margins S Y X D (b+r) := fun _ a => (h _ a).symm
  rcases l with w|⟨_,w⟩
  · have := cross_gap (j:=j) h hi w
    exact ⟨by omega,x.compare hi hj e w⟩
  simp only [square,earlier] at w
  unfold lead
  split at w <;> rename_i z
  · rw [if_pos z]
    have := cross_gap g hi w
    have m := y.compare hi hj e w
    rw [lead,if_pos z] at m
    exact ⟨m,by omega⟩
  rw [if_neg z]
  have := cross_gap g hj w
  have m := y.compare hj hi e.symm w
  rw [lead,← e,if_neg z] at m
  exact ⟨m,by omega⟩

def Separated (S : Finset ι) (C : ι → κ) (X Y : ι → ℕ) (O : κ → Bool) (D : Row) (r : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, C i=C j →
    leftSquare (O (C i)) (square C X Y D i) (square C X Y D j) →
    X i+r<X j ∧ lead (O (C i)) r (Y i) (Y j)

/-- Simultaneous trimming in observation (i), with an extra margin r to
allow the coordinates of symbols to be returned to their vertices. -/
theorem trimmed_boxes [DecidableEq κ] [DecidableEq ι] {n : ℕ} (m : Matching S X Y n)
    (x : SingleAt S C X D) (y : SingleAt S C Y D) (a : InBoxes S C X Y O b) (r : ℕ) :
    ∃ A ⊆ S, #(S \ A) ≤ 3*#D*(2*(b+r)+1) ∧
      #(A.image (square C X Y D)) ≤ 2*#D+#(S.image C) ∧
      margins A X Y D (b+r) ∧ Separated A C X Y O D r := by
  obtain ⟨A,s,c,h,p,q⟩ := thin m x y a r
  have t := total_squares (x.sub s) (y.sub s) p
  exact ⟨A,s,c,t.trans (Nat.add_le_add_left (card_le_card (image_subset_image s)) _),
    h,fun _ hi _ hj => square_spans h p q hi hj⟩
end CycleLengths.Shorten
