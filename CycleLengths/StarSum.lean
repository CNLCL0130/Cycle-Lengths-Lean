import CycleLengths.StarCell

namespace CycleLengths.Raise
open Finset Mesh
variable {ι : Type*} {I : Finset ι} {z : ι → ℕ} {E : ι → Row}
  {M D L e K m W Q y o : ℕ} {J X S : Row} {β : ℚ}

lemma Prepared.partition [NeZero M] (p : Prepared M D L e K m β J X W Q y I z E) :
    ∃ P, Tiling P (range W) ∧ #P ≤ K ∧
      (mean X J+(∑ k ∈ I, mean (E k) J))*W ≤
      (↑(∑ H ∈ P, Budget.credit (attainable M β J X W Q y I z E) H):ℚ)+(loss D m β+β)*W := by
  obtain ⟨P,G,u⟩ := p.scheme.subdivide W p.kw _
    (trials_size (first W y X) (rightSets M β J Q z E) (leftSets M β J Q z E) D p.sz)
  have be := p.scheme.cfg.be
  refine ⟨P,u.tile,u.small,subtotal be p.scheme.pe (loss_pos _ _ be).le p.bound u.tile u.sub
    (by simpa only [card_range] using u.lost) ?_⟩
  intro H h
  have g := u.sub h
  exact p.cell (u.tile.int H g) (u.tile.sub g)
    (by simpa only [card_range] using (u.sizes H g).1) (u.flat H h)

/-- Lemma 3.8 with separate endpoint and uniformity errors. W counts the positions of
the middle interval. The first position on the savings scale is o = c-y+1.
A translation of that scale can be used for arbitrary integer c. -/
theorem lemma3_8 [NeZero M] (p : Prepared M D L e K m β J X W Q y I z E)
    (cover : slide o (attainable M β J X W Q y I z E) ⊆ S) :
    ∃ P, Tiling P (Ico o (o+W)) ∧ #P ≤ K ∧
      (mass J X I E:ℚ) ≤ (↑(∑ H ∈ P, Budget.credit S H):ℚ)+
        (↑(#J-W):ℚ)+(loss D m β+β)*W := by
  obtain ⟨P,t,c,h⟩ := p.partition
  refine ⟨P.image (slide o),slide_tiling t o,card_image_le.trans c,?_⟩
  have v : (↑(∑ H ∈ P, Budget.credit (attainable M β J X W Q y I z E) H):ℚ)
      ≤ ↑(∑ H ∈ P.image (slide o), Budget.credit S H) := Nat.cast_le.mpr (slide_sum P cover)
  have u := mul_le_mul_of_nonneg_right p.bound
    (sub_nonneg.mpr (Nat.cast_le.mpr p.le) : (0:ℚ) ≤ #J-W)
  rw [mass_eq,Nat.cast_sub p.le]
  linarith
end CycleLengths.Raise
