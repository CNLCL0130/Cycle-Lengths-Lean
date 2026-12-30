import CycleLengths.IntegerCredit
namespace CycleLengths.Raise
open Mesh Finset
variable {o : ℤ} {S : Set ℤ} {H X : Row} {P : Finset Row} {n : ℕ}

structure TilingZ (P : Finset (Finset ℤ)) (c : ℤ) (w y : ℕ) : Prop where
  union : ∀ x : ℤ, x ∈ P.biUnion id ↔ ∃ p ∈ Ico (y-w) y, x=c-(p:ℤ)
  dis : (P : Set (Finset ℤ)).PairwiseDisjoint id
  int : ∀ H ∈ P, ∃ a b : ℤ, ∀ x : ℤ, x ∈ H ↔ a ≤ x ∧ x<b

lemma translate_partition (t : Tiling P (range n)) {y : ℕ} (h : n ≤ y) (c : ℤ) :
    TilingZ (P.image (translateZ (c+1-y))) c n y := by
  let o := c+1-y
  constructor
  · intro x
    constructor
    · intro u
      obtain ⟨A,hA,m⟩ := mem_biUnion.mp u
      obtain ⟨J,hj,rfl⟩ := mem_image.mp hA
      obtain ⟨l,e⟩ := translated_iff.mp m
      have := mem_range.mp (t.sub hj e)
      exact ⟨(c-x).toNat,mem_Ico.mpr (by omega),by omega⟩
    rintro ⟨p,m,rfl⟩
    obtain ⟨l,u⟩ := mem_Ico.mp m
    have e : (c-p-o).toNat ∈ range n := mem_range.mpr (by unfold o;omega)
    rw [← t.union] at e
    obtain ⟨J,hj,hx⟩ := mem_biUnion.mp e
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hj,translated_iff.mpr ⟨by omega,hx⟩⟩
  · intro A ha B hb ne
    obtain ⟨J,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨K,hk,rfl⟩ := mem_image.mp hb
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (t.dis hj hk (fun e => ne (congrArg _ e)))
      (translated_iff.mp hx).2 (translated_iff.mp hy).2
  intro A ha
  obtain ⟨J,hj,rfl⟩ := mem_image.mp ha
  obtain ⟨a,b,rfl⟩ := t.int J hj
  refine ⟨o+a,o+b,fun x => ?_⟩
  rw [translated_iff,mem_Ico]
  unfold o;omega

variable {ι : Type*} {I : Finset ι} {z : ι → ℕ} {E : ι → Row}
  {M D L e K m W Q y : ℕ} {J : Row} {β : ℚ}

theorem lemma3_8_integer [NeZero M] (p : Prepared M D L e K m β J X W Q y I z E)
    (c : ℤ) (cover : ∀ i ∈ attainable M β J X W Q y I z E, c+1-y+(i:ℤ) ∈ S) :
    ∃ P, TilingZ P c W y ∧ #P ≤ K ∧
      (mass J X I E:ℚ) ≤ (↑(∑ H ∈ P, creditZ S H):ℚ)+
        (↑(#J-W):ℚ)+(loss D m β+β)*W := by
  obtain ⟨P,t,k,h⟩ := p.partition
  refine ⟨_,translate_partition t p.wy c,card_image_le.trans k,?_⟩
  rw [sum_image (translateZ_inj _).injOn]
  have v : (↑(∑ H ∈ P, Budget.credit (attainable M β J X W Q y I z E) H):ℚ)
      ≤ ↑(∑ H ∈ P, creditZ S (translateZ (c+1-y) H)) :=
    Nat.cast_le.mpr (sum_le_sum (fun H _ => translate_credit H cover))
  have u := mul_le_mul_of_nonneg_right p.bound
    (sub_nonneg.mpr (Nat.cast_le.mpr p.le) : (0:ℚ) ≤ #J-W)
  rw [mass_eq,Nat.cast_sub p.le]
  linarith
end CycleLengths.Raise
