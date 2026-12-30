import CycleLengths.PayBoth
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}

theorem discard_high (n C : ℕ) (F : Row) :
    ∃ A : Row, #A ≤ 3*C*#F ∧
      ∀ x ∉ A, ∀ y<n, C*#(Icc x y ∩ F) ≤ #(Icc x y) := by
  classical
  let D := (range n).powerset.filter fun I => Interval I ∧ #I < C*#(I ∩ F)
  let f := fun i => (C:ℚ)*flag F i
  have sum_eq (I : Row) : ∑ i ∈ I, f i = (C:ℚ)*#(I ∩ F) := by
    simp only [f,← mul_sum,← total_mean,mul_comm (#I:ℚ) (mean F I),Raise.card_mean]
  have nonneg (i) : 0 ≤ f i := mul_nonneg (Nat.cast_nonneg _) (flag_bounds _ _).1
  have cost (I) (h : I ∈ D) : I.Nonempty ∧ Interval I ∧ (#I:ℚ) ≤ ∑ i ∈ I, f i := by
    obtain ⟨_,l,u⟩ := mem_filter.mp h
    refine ⟨?_,l,by rw [sum_eq];exact_mod_cast u.le⟩
    rcases I.eq_empty_or_nonempty with rfl|ne
    · simp at u
    exact ne
  refine ⟨D.biUnion id,?_,?_⟩
  · have z := covering D f nonneg cost
    rw [sum_eq,← mul_assoc] at z
    have y : #(D.biUnion id) ≤ 3*C*#(D.biUnion id ∩ F) := by exact_mod_cast z
    exact y.trans (Nat.mul_le_mul_left _ (card_le_card inter_subset_right))
  intro x h y hy
  apply le_of_not_gt;intro e
  have l : x ≤ y := by
    apply le_of_not_gt;intro m
    simp [Icc_eq_empty_of_lt m] at e
  have a : Icc x y ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,⟨x,y+1,?_⟩,e⟩
    · exact fun _ k => mem_range.mpr ((mem_Icc.mp k).2.trans_lt hy)
    ext; simp only [mem_Icc,mem_Ico];omega
  exact h (mem_biUnion.mpr ⟨_,a,mem_Icc.mpr ⟨le_rfl,l⟩⟩)

def NegPairs (H : Row) (σ : ℕ → ℕ) (ε : ℚ) (L b : ℕ) (S : Row) :=
  ∀ x ∈ S, ∀ y ∈ S, x+b ≤ y → b ≤ apart (σ x) (σ y) → negative H σ ε L b x y

lemma solo_clear (s : Board n H σ) (q : Solo H σ F S ε r w L u v)
    (e : 0 ≤ ε) (sl : Slack r w L t u v) (p : 4*coefficient L*(4*w+2+t) ≤ b)
    (active : S ⊆ activeEnds H σ)
    (ok : ∀ x ∉ A, ∀ y<n, 4*coefficient L*#(Icc x y ∩ F) ≤ #(Icc x y)) :
    NegPairs H σ ε L b (S \ A) := by
  intro x hx y hy f _
  obtain ⟨i,j⟩ := mem_sdiff.mp hx
  have k := (mem_sdiff.mp hy).1
  exact q.negative s e sl i k f p (ok _ j _ (s.fits (active k)))

lemma dense_twice (s : Board n H σ)
    (d : ∀ x ∈ S, ∀ y ∈ S, Disjoint (band x y) (band (σ x) (σ y)))
    (l : ∀ x ∈ S, ∀ y ∈ S, (L:ℚ)*pressure H ε (band x y) ≤ -(#(band x y):ℚ)+v)
    (h : ∀ x ∈ S, ∀ y ∈ S, (L:ℚ)*pressure H ε (band (σ x) (σ y)) ≤ -(#(band (σ x) (σ y)):ℚ)+v)
    (z : 2*v ≤ b) : NegPairs H σ ε L b S := by
  intro i hi j hj w u
  have m : (b:ℚ) ≤ #(band i j) := Nat.cast_le.mpr (by rw [band_size,apart];omega)
  have q : (b:ℚ) ≤ #(band (σ i) (σ j)) := Nat.cast_le.mpr (by rw [band_size];omega)
  have a := (s.subadd (d _ hi _ hj) ε).trans
    (add_le_add (debt_le _ _ _ _) (debt_le _ _ _ _))
  have x := mul_le_mul_of_nonneg_left a (by positivity : (0:ℚ) ≤ L)
  unfold negative
  linarith [l i hi j hj,h i hi j hj,Nat.cast_nonneg (α:=ℚ) b]
end CycleLengths.Shorten
