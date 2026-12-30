import CycleLengths.Subtotal

namespace CycleLengths.Raise
open Mesh Finset
variable {ι : Type*} {I : Finset ι} {z : ι → ℕ} {E : ι → Row}
  {M D L e K m W Q y : ℕ} {J X H : Row} {β : ℚ}

/-- J is the outer cell. W is the size of the middle interval, ending just before y.
X is the leaf set of the distinguished star. I indexes the other stars. -/
structure Prepared (M D L e K m : ℕ) (β : ℚ) (J X : Row) (W Q y : ℕ)
    (I : Finset ι) (z : ι → ℕ) (E : ι → Row) : Prop where
  scheme : Scheme M D L e K m β
  int : Interval J
  large : refinement K L * e ≤ #J
  ample : (M:ℚ) ≤ β*#J
  kw : K ≤ W
  le : W ≤ #J
  wide : #J ≤ 2*W
  fit : 3*#J ≤ Q*L
  wy : W ≤ y
  mid : Ico (y-W) y ⊆ J
  clean : Clean M (refinement K L) β X J
  seed : 2*β*D ≤ mean X J-β
  sz : #I ≤ m
  pair : ∀ k ∈ I, Halves J Q (z k)
  regular : ∀ k ∈ I, Clean M (refinement K L) β (E k) J
  rich : ∀ k ∈ I, 12*β ≤ mean (E k) J ∧ 1/(D:ℚ)+3*β ≤ mean (E k) J
  bound : mean X J+∑ k ∈ I, mean (E k) J ≤ 1

def first (W y : ℕ) (X : Row) := pull W (fun i => y-1-i) X
def rightSets (M : ℕ) [NeZero M] (β : ℚ) (J : Row) (Q : ℕ) (z : ι → ℕ) (E : ι → Row) (k : ι) :=
  plusHalf Q (z k) (leaves M β (E k) J)
def leftSets (M : ℕ) [NeZero M] (β : ℚ) (J : Row) (Q : ℕ) (z : ι → ℕ) (E : ι → Row) (k : ι) :=
  minusHalf Q (z k) (leaves M β (E k) J)

def attainable (M : ℕ) [NeZero M] (β : ℚ) (J X : Row) (W Q y : ℕ) (I : Finset ι)
    (z : ι → ℕ) (E : ι → Row) :=
  sums (first W y X) (rightSets M β J Q z E) (leftSets M β J Q z E) I

def mass (J X : Row) (I : Finset ι) (E : ι → Row) :=
  #(J ∩ X) + ∑ k ∈ I, #(J ∩ E k)

lemma mass_eq (J X : Row) (I : Finset ι) (E : ι → Row) :
    (mass J X I E:ℚ) = (mean X J+∑ k ∈ I, mean (E k) J)*#J := by
  rw [mass,Nat.cast_add,Nat.cast_sum,add_mul,sum_mul,card_mean]
  simp only [card_mean]

lemma Prepared.cell [NeZero M] (p : Prepared M D L e K m β J X W Q y I z E)
    (int : Interval H) (sub : H ⊆ range W) (size : W ≤ K*#H)
    (reg : ∀ Z ∈ trials D (first W y X) (rightSets M β J Q z E) (leftSets M β J Q z E) I,
      Regular Z H β L) :
    (mean X J+(∑ k ∈ I, mean (E k) J)-loss D m β)*#H ≤
      (Budget.credit (attainable M β J X W Q y I z E) H:ℚ) := by
  have cfg := p.scheme.cfg
  obtain ⟨pos,err,big,fit⟩ := scales p.wide p.scheme.kp cfg.lp p.scheme.ep p.large p.fit size
    ((card_le_card sub).trans (card_range _).le) p.le
  obtain ⟨i,cell⟩ := repr_cell int pos
  have h := p.wy
  have yp := p.scheme.kp.trans_le (p.kw.trans p.wy)
  have chart := left_chart (Q:=W) (z:=y-1) (H:=J) M (by omega)
    (by rw [Nat.sub_add_cancel yp];exact p.mid)
  have seed := chart.density (p.clean.all cfg.mp cfg.be.le) sub int
    (big.trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)))
  let b := fun k => mean (leaves M β (E k) J) J
  have sources (k) (hk : k ∈ I) :
      Source D M (#H/L) β (b k) (mean (E k) J) (rightSets M β J Q z E k) (leftSets M β J Q z E k) := by
    have l : mean (E k) J-2*β ≤ b k := retain_mass cfg.mp cfg.be.le _ _
    obtain ⟨r,s⟩ := p.rich k hk
    exact ⟨halves (p.pair k hk) (p.regular k hk) cfg.mp cfg.be p.int p.ample big fit,
      by linarith,by linarith,l⟩
  have er : 1 ≤ β*(#H/L:ℕ) := p.scheme.pe.symm.le.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr err) cfg.be.le)
  exact cell_credit cfg cell er sources reg p.seed seed p.bound p.sz (Subset.refl _)
end CycleLengths.Raise
