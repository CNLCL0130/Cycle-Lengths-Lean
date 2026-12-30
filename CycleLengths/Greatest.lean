import CycleLengths.Brackets
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {P R : Row} {big : ℕ → Row} {dest₀ : ℕ → ℕ} {dense : ℕ → Prop}

variable {K E : ℚ}
open scoped Classical


lemma widest (σ : ℕ → ℕ) (p : 2*w+1 < #S) :
    ∃ x ∈ S, ∃ y ∈ S, x+2*w<y ∧
      ∀ i ∈ S, i ∉ cutsNear (2*w) x y → σ i ∈ band (σ x) (σ y) := by
  let P := (S ×ˢ S).filter fun z => z.1+2*w<z.2
  have mem {x y} (a : x ∈ S) (b : y ∈ S) (h : x+2*w<y) : (x,y) ∈ P :=
    mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,h⟩
  have ne : S.Nonempty := card_pos.mp (by omega)
  have gap : S.min' ne + 2*w < S.max' ne := by
    have z := card_le_card (show S ⊆ Icc (S.min' ne) (S.max' ne) from fun _ h =>
      mem_Icc.mpr ⟨S.min'_le _ h,S.le_max' _ h⟩)
    rw [Nat.card_Icc] at z
    omega
  obtain ⟨⟨x,y⟩,m,k⟩ := exists_max_image P (fun z => apart (σ z.1) (σ z.2))
    ⟨_,mem (S.min'_mem ne) (S.max'_mem ne) gap⟩
  obtain ⟨v,q⟩ := mem_filter.mp m
  obtain ⟨a,b⟩ := mem_product.mp v
  refine ⟨x,a,y,b,q,?_⟩
  intro i t g
  simp only [cutsNear,mem_union,disk_mem] at g
  have bound (j) (u : j ∈ S) (l : j+2*w< i ∨ i+2*w<j) :
      apart (σ j) (σ i) ≤ apart (σ x) (σ y) := by
    rcases l with e|e
    · exact k _ (mem u t e)
    have h : apart (σ i) (σ j) ≤ apart (σ x) (σ y) := k _ (mem t u e)
    unfold apart at *
    omega
  have c := bound x a (by omega)
  have d := bound y b (by omega)
  rw [band_mem]
  unfold apart at c d
  omega

lemma Board.widest (s : Board n H σ) (p : 12*w+4 < #S) (live : S ⊆ activeEnds H σ) :
    ∃ x ∈ S, ∃ y ∈ S, x+2*w<y ∧ 2*w<apart (σ x) (σ y) ∧
      #S ≤ #(band (σ x) (σ y))+(8*w+2) ∧
      #(Icc x y ∩ S) ≤ #(linksTo H σ (Icc x y) (band (σ x) (σ y)))+(8*w+2) := by
  obtain ⟨x,hx,y,hy,e,k⟩ := Shorten.widest (S:=S) (w:=w) σ (by omega)
  let D := cutsNear (2*w) x y
  let J := band (σ x) (σ y)
  have cost : #D ≤ 8*w+2 := (cuts_size _ _ _).trans (by omega)
  have z : #S ≤ #J+(8*w+2) := by
    have sub : S ⊆ J.image σ ∪ D := by
      intro i h
      exact mem_union.mpr (or_iff_not_imp_right.mpr fun d => mem_image.mpr ⟨_,k i h d,s.inv _⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le cost))
  refine ⟨x,hx,y,hy,e,?_,z,?_⟩
  · unfold J at z
    rw [band_size] at z
    omega
  have sub : Icc x y ∩ S ⊆ linksTo H σ (Icc x y) J ∪ D := by
    intro i h
    obtain ⟨m,l⟩ := mem_inter.mp h
    exact mem_union.mpr (or_iff_not_imp_right.mpr fun d => mem_linksTo.mpr ⟨m,live l,k i l d⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left cost _))

def branchError (L w d : ℕ) (u v : ℚ) :=
  (L:ℚ)*(u+10*w+5)+v+(L+1:ℚ)*(d+8*w+2)

lemma Protected.credit (s : Board n H σ) (p : Protected H σ ε w u S)
    (live : S ⊆ activeEnds H σ) (dnt : DenseSide H ε L v (S.image σ))
    (sep : ∀ x ∈ S, ∀ y ∈ S, Disjoint (Icc x y) (band (σ x) (σ y)))
    (convex : Solid X) (inside' : S ⊆ X) (mass : 12*w+4 < #S) (loss : #((X ∩ A) \ S) ≤ d) :
    ∃ x ∈ S, ∃ y ∈ S, x+2*w<y ∧
      L*(#(Icc x y ∩ A):ℚ)+#(X ∩ A) ≤ L*pressure H ε (Icc x y)+branchError L w d u v := by
  have h := inside'
  obtain ⟨x,hx,y,hy,e,q,f,g⟩ := s.widest mass live
  have st := p _ hx _ hy e q
  rw [s.debt_union (sep _ hx _ hy)] at st
  have lo := mul_le_mul_of_nonneg_left st (by positivity : (0:ℚ) ≤ L)
  have hi := dnt _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  have l : (#(X ∩ A):ℚ) ≤ #(band (σ x) (σ y))+(8*(w:ℚ)+2)+d := by
    have l := card_sdiff_add_card_inter (X ∩ A) S
    have t : #((X ∩ A) ∩ S) ≤ #S := card_le_card inter_subset_right
    exact_mod_cast (show #(X ∩ A) ≤ #(band (σ x) (σ y))+(8*w+2)+d by omega)
  have z : (#(Icc x y ∩ A):ℚ) ≤ #(linksTo H σ (Icc x y) (band (σ x) (σ y)))+(8*(w:ℚ)+2)+d := by
    have sub : Icc x y ∩ A ⊆ (Icc x y ∩ S) ∪ ((X ∩ A) \ S) := by
      intro i hi'
      obtain ⟨m,n⟩ := mem_inter.mp hi'
      exact mem_union.mpr (if b : i ∈ S then .inl (mem_inter.mpr ⟨m,b⟩)
        else .inr (mem_sdiff.mpr ⟨mem_inter.mpr ⟨convex _ (h hx) _ (h hy) m,n⟩,b⟩))
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add g loss))
  have a : (0:ℚ) ≤ L := Nat.cast_nonneg _
  refine ⟨x,hx,y,hy,e,?_⟩
  unfold branchError
  linarith [mul_le_mul_of_nonneg_left z a,mul_le_mul_of_nonneg_left (debt_le H σ ε (Icc x y)) a,
    mul_le_mul_of_nonneg_left (debt_le H σ ε (band (σ x) (σ y))) a]
end CycleLengths.Shorten
