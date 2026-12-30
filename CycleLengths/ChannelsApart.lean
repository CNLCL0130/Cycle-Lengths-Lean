import CycleLengths.ChannelBoxes
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {ι : Type*} {R : Finset ι} {X₁ X₂ : ι → ℕ} {G : ι → BoxName}

lemma Net.outside (h : Net H σ M F ε r m L b S tag pieces) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (tiny : 4*L*u < b) (l : r<b) (z : Padding S D σ tag r b)
    (p : Bundle S D σ tag R G X₁) (q : Bundle S D σ tag R G X₂)
    (e : ∀ i ∈ R, X₁ i<σ (X₁ i)) (link : ∀ i ∈ R, σ (X₁ i)=X₂ i) :
    ApartBoxes R G X₁ X₂ r := by
  have left (i) (hi : i ∈ R) (j) (hj : j ∈ R) (eq : G i=G j) :
      tag (X₁ i)=tag (X₁ j) ∧ tag (σ (X₁ i))=tag (σ (X₁ j)) := by
    rw [link _ hi,link _ hj];exact oriented_tags p e link hi hj eq
  have right (i) (hi : i ∈ R) (j) (hj : j ∈ R) (eq : G i=G j) :
      tag (X₂ i)=tag (X₂ j) ∧ tag (σ (X₂ i))=tag (σ (X₂ j)) := by
    rw [← link _ hi,← link _ hj,s.inv,s.inv];exact (left _ hi _ hj eq).symm
  refine ⟨isolated_of_channels h s o tiny l z p p left left,
    isolated_of_channels h s o tiny l z q q right right,
    isolated_of_channels h s o tiny l z p q left right,
    isolated_of_channels h s o tiny l z q p right left,?_⟩
  intro i hi j hj eq
  have a := h.before (p i hi).1 (e _ hi)
  rw [link _ hi,(oriented_tags p e link hi hj eq).2] at a
  exact a _ (h.home _ (p _ hi).1) _ (h.home _ (q _ hj).1)

lemma Net.freeL (h : Net H σ M F ε r m L b S tag pieces) (p : Bundle S D σ tag R G X₁)
    (t : ∀ i ∈ R, ∀ j ∈ R, G i=G j → tag (X₁ i)=tag (X₁ j)) :
    freeSides R G X₁ M := by
  intro i hi j hj e x hx a c
  have y := h.home _ (p _ hj).1
  rw [← t _ hi _ hj e] at y
  exact disjoint_left.mp ((h.patch _).clean (h.home _ (p _ hi).1) y) (mem_Icc.mpr ⟨a,c⟩) hx

lemma Net.inside (h : Net H σ M F ε r m L b S tag pieces) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (tiny : 4*L*u < b) (l : r<b)
    (p : Bundle S D σ tag R G X₁)
    (e : ∀ i ∈ R, X₁ i<σ (X₁ i)) (link : ∀ i ∈ R, σ (X₁ i)=X₂ i) :
    InBoxes R G X₁ X₂ (fun _ => false) b := by
  intro i _ j hj k hk gap
  obtain ⟨a,g⟩ := mem_filter.mp hj
  obtain ⟨c,f⟩ := mem_filter.mp hk
  have t := oriented_tags p e link a c (g.trans f.symm)
  have m : X₁ j ∈ channel S σ tag (tag (X₁ j)) (tag (X₂ j)) :=
    channel_mem.mpr ⟨(p _ a).1,rfl,by rw [link _ a]⟩
  have w : X₁ k ∈ channel S σ tag (tag (X₁ j)) (tag (X₂ j)) :=
    channel_mem.mpr ⟨(p _ c).1,t.1.symm,by rw [link _ c,t.2]⟩
  change X₂ k ≤ X₂ j+b
  apply le_of_not_gt
  rw [← link _ a,← link _ c]
  intro rise
  have d : b ≤ CycleLengths.Shorten.apart (σ (X₁ j)) (σ (X₁ k)) := by unfold CycleLengths.Shorten.apart;omega
  have g' := h.neg _ _ _ m _ w gap.le d
  have u' := o.reverse s (h.patch _) (h.patch _) (h.remote m) (h.casts m) (h.casts w)
    tiny l gap.le d g'
  omega

lemma bundle_count (p : Bundle S D σ tag R G X₁) (q : Bundle S D σ tag R G X₂)
    (e : ∀ i ∈ R, X₁ i<σ (X₁ i)) (link : ∀ i ∈ R, σ (X₁ i)=X₂ i) :
    #(R.image G) ≤ #(S.image tag)^2 := by
  let A := S.image tag
  let C := fun t : ℕ × ℕ => codePair t.1 t.2
  have sub : R.image G ⊆ (A ×ˢ A).image C := by
    intro j hj
    obtain ⟨i,m,rfl⟩ := mem_image.mp hj
    refine mem_image.mpr ⟨(tag (X₁ i),tag (X₂ i)),mem_product.mpr
      ⟨mem_image_of_mem _ (p _ m).1,mem_image_of_mem _ (q _ m).1⟩,?_⟩
    rw [(p _ m).2.2,codeEnd,if_pos (e _ m),link _ m]
  exact (card_le_card sub).trans (card_image_le.trans (by simp only [A,card_product,pow_two];exact le_rfl))
end CycleLengths.Shorten
