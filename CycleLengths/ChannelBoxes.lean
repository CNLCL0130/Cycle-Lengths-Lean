import CycleLengths.Channels
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}

variable {ι : Type*} {R : Finset ι} {X₁ X₂ : ι → ℕ} {G : ι → BoxName}

def codePair (a b : ℕ) : BoxName := ((a,b),0,0)

def codeEnd (tag σ : ℕ → ℕ) (x : ℕ) :=
  if x < σ x then codePair (tag x) (tag (σ x)) else codePair (tag (σ x)) (tag x)

lemma Net.before (h : Net H σ M F ε r m L b S tag pieces)
    (v : x ∈ S) (p : x<σ x) :
    precedes r (pieces (tag x)) (pieces (tag (σ x))) := by
  obtain ⟨u,_,ne⟩ := h.safe _ v
  exact (h.apart _ _ ne).resolve_right fun w =>
    by have := w _ (h.home _ u) _ (h.home _ v);omega

lemma Net.sameCode (h : Net H σ M F ε r m L b S tag pieces)
    (i : x ∈ S) (j : y ∈ S) (l : tag x=tag y) (e : tag (σ x)=tag (σ y)) :
    codeEnd tag σ x=codeEnd tag σ y := by
  have z : x<σ x ↔ y<σ y := by
    constructor
    · intro o
      have p := h.before i o
      rw [l,e] at p
      have := p _ (h.home _ j) _ (h.home _ (h.safe _ j).1)
      omega
    intro o
    have p := h.before j o
    rw [← l,← e] at p
    have := p _ (h.home _ i) _ (h.home _ (h.safe _ i).1)
    omega
  simp only [codeEnd,l,e,z]

def Bundle (S D : Row) (σ tag : ℕ → ℕ) (R : Finset ι) (G : ι → BoxName) (X : ι → ℕ) :=
  ∀ i ∈ R, X i ∈ S ∧ X i ∉ D ∧ G i=codeEnd tag σ (X i)

lemma oriented_tags (p : Bundle S D σ tag R G X₁)
    (e : ∀ i ∈ R, X₁ i<σ (X₁ i)) (l : ∀ i ∈ R, σ (X₁ i)=X₂ i)
    {i j} (hi : i ∈ R) (hj : j ∈ R) (eq : G i=G j) :
    tag (X₁ i)=tag (X₁ j) ∧ tag (X₂ i)=tag (X₂ j) := by
  have z := (p _ hi).2.2.symm.trans (eq.trans (p _ hj).2.2)
  simp only [codeEnd,if_pos (e _ hi),if_pos (e _ hj)] at z
  simp only [l i hi,l j hj,codePair,Prod.mk.injEq,and_true] at z
  exact z

lemma isolated_of_channels (h : Net H σ M F ε r m L b S tag pieces) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (tiny : 4*L*u < b) (l : r<b) (z : Padding S D σ tag r b)
    (p : Bundle S D σ tag R G X₁) (q : Bundle S D σ tag R G X₂)
    (left : ∀ i ∈ R, ∀ j ∈ R, G i=G j →
      tag (X₁ i)=tag (X₁ j) ∧ tag (σ (X₁ i))=tag (σ (X₁ j)))
    (right : ∀ i ∈ R, ∀ j ∈ R, G i=G j →
      tag (X₂ i)=tag (X₂ j) ∧ tag (σ (X₂ i))=tag (σ (X₂ j))) :
    Isolated R G X₁ X₂ r := by
  intro i hi j hj k hk a ha eq f ne le
  obtain ⟨wi,ni,gi⟩ := p _ hi
  obtain ⟨wj,nj,_⟩ := p _ hj
  obtain ⟨wk,nk,gk⟩ := q _ hk
  obtain ⟨wa,na,_⟩ := q _ ha
  obtain ⟨i₁,i₂⟩ := left _ hi _ hj eq
  obtain ⟨j₁,j₂⟩ := right _ hk _ ha f
  by_cases g : tag (X₁ i)=tag (X₂ k)
  · have d : tag (σ (X₁ i)) ≠ tag (σ (X₂ k)) :=
      fun d => ne (gi.trans ((h.sameCode wi wk g d).trans gk.symm))
    rcases h.channels (a:=tag (X₁ i)) s o tiny l z d with v|v
    · exact v _ (mem_sdiff.mpr ⟨channel_mem.mpr ⟨wj,i₁.symm,i₂.symm⟩,nj⟩)
        _ (mem_sdiff.mpr ⟨channel_mem.mpr ⟨wa,j₁.symm.trans g.symm,j₂.symm⟩,na⟩)
    have := v _ (mem_sdiff.mpr ⟨channel_mem.mpr ⟨wk,g.symm,rfl⟩,nk⟩)
      _ (mem_sdiff.mpr ⟨channel_mem.mpr ⟨wi,rfl,rfl⟩,ni⟩)
    omega
  rcases h.apart _ _ g with v|v
  · rw [i₁,j₁] at v
    exact v _ (h.home _ wj) _ (h.home _ wa)
  have := v _ (h.home _ wk) _ (h.home _ wi)
  omega
end CycleLengths.Shorten
