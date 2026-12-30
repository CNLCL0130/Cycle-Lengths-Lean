import CycleLengths.Greatest
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {P R : Row} {big : ℕ → Row} {dest₀ : ℕ → ℕ} {dense : ℕ → Prop}

variable {K E : ℚ}
open scoped Classical


lemma balance_density (H X) : balance H X = (2*mean H X-1)*#X := by
  rw [sub_mul,mul_assoc,Raise.card_mean,one_mul,balance]
  have h : (#(X \ H):ℚ)+#(X ∩ H)=#X := by exact_mod_cast card_sdiff_add_card_inter X H
  linarith

lemma balance_trim (sub : Y ⊆ X) (H) : balance H X ≤ balance H Y+#(X \ Y) := by
  have a : balance H X=balance H Y+balance H (X \ Y) := by
    rw [← balance_union disjoint_sdiff_self_right,union_sdiff_of_subset sub]
  rw [a,balance_eq H (X \ Y)]
  linarith [Nat.cast_nonneg (α:=ℚ) #((X \ Y) \ H)]

lemma credit_means (ne : 0 < #I) (sub : I ⊆ X)
    (h : |mean H I-mean H X| ≤ η) (l : |mean A I-mean A X| ≤ η)
    (e : 0 ≤ ε) (est : L*(#(I ∩ A):ℚ)+#(X ∩ A) ≤ L*pressure H ε I+E)
    (cost : 2*E ≤ #(X ∩ A)) :
    (2*(L:ℚ)+1)*#(X ∩ A) ≤ (2*(L:ℚ))*balance H X+6*L*η*#X := by
  have f := est.trans (add_le_add (mul_le_mul_of_nonneg_left (pressure_le H _ I e)
    (by positivity : (0:ℚ) ≤ L)) le_rfl)
  rw [balance_density,← Raise.card_mean A I] at f
  have b : mean A X * #I ≤ #(X ∩ A) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) (mean_bounds A X).1).trans
      (Raise.card_mean A X).le
  have t : (2*(L:ℚ)+1)*mean A X ≤ 2*L*(2*mean H X-1)+6*L*η := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr ne : (0:ℚ) < #I)
    have m : (0:ℚ) ≤ L*#I := by positivity
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp h).2 m,
      mul_le_mul_of_nonneg_right (abs_le.mp l).1 m]
  rw [balance_density,← Raise.card_mean A X]
  linarith [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℚ) #X)]

def Disciplined (X A G : Row) (w : ℕ) (η : ℚ) :=
  ∀ i ∈ G, ∀ J ⊆ X, i ∈ J → Interval J → w ≤ #J → |mean A J-mean A X| ≤ η

lemma Disciplined.sub (h : Disciplined X A S w η) (z : R ⊆ S) : Disciplined X A R w η :=
  fun _ i => h _ (z i)

lemma inclusive (x y : ℕ) : Interval (Icc x y) := by
  refine ⟨x,y+1,?_⟩
  ext;simp only [mem_Icc,mem_Ico];omega

theorem Protected.mixed (s : Board n H σ) (p : Protected H σ ε w u S)
    (ep : 0 ≤ ε) (live : S ⊆ activeEnds H σ) (dnt : DenseSide H ε L v (S.image σ))
    (sep : ∀ x ∈ S, ∀ y ∈ S, Disjoint (Icc x y) (band (σ x) (σ y)))
    (convex : Solid X) (sub : S ⊆ X) (mass : 12*w+4 < #S) (loss : #((X ∩ A) \ S) ≤ d)
    (ch : Disciplined X H S w η) (ca : Disciplined X A S w η)
    (cost : 2*branchError L w d u v ≤ #(X ∩ A))
    (trim : Y ⊆ X) (count : Y ∩ B ⊆ X ∩ A)
    (bal : (#Y:ℚ) ≤ L*balance H Y+v) (err : 6*L*η*#X+2*L*(#(X \ Y):ℚ) ≤ E) :
    Contributes H B L (2*L) v E Y := by
  obtain ⟨x,a,y,b,k,h⟩ := p.credit s live dnt sep convex sub mass loss
  have z := convex _ (sub a) _ (sub b)
  have t : w < #(Icc x y) := by rw [Nat.card_Icc];omega
  have m := mem_Icc.mpr (show x ≤ x ∧ x ≤ y by omega)
  have q := credit_means (Nat.zero_lt_of_lt t) z (ch _ a _ z m (inclusive _ _) t.le)
    (ca _ a _ z m (inclusive _ _) t.le) ep h cost
  refine ⟨bal,?_⟩
  have l : (0:ℚ) ≤ 2*L := by positivity
  linarith [mul_le_mul_of_nonneg_left (balance_trim trim H) l,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card count) :
      (#(Y ∩ B):ℚ) ≤ #(X ∩ A)) (by positivity : (0:ℚ) ≤ 2*L+1)]

lemma contribute_zero (bal : (#Y:ℚ) ≤ L*balance H Y+v)
    (err : 2*v ≤ E) (empty : Disjoint Y B) : Contributes H B L (2*L) v E Y := by
  refine ⟨bal,?_⟩
  rw [disjoint_iff_inter_eq_empty.mp empty,card_empty,Nat.cast_zero,mul_zero]
  linarith [Nat.cast_nonneg (α:=ℚ) #Y]
end CycleLengths.Shorten
