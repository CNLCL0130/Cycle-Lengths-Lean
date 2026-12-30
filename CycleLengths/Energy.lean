import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Max

/-! Conditional means on finite partitions and the energy identity of Lemma 3.7.
Everything here uses exact rational arithmetic. -/
namespace CycleLengths.Mesh
open Finset
abbrev Row := Finset ℕ
def flag (X : Row) (i : ℕ) : ℚ := if i ∈ X then 1 else 0
def mean (X J : Row) : ℚ := (∑ i ∈ J, flag X i) / #J
def block (N : ℕ) (g : ℕ → ℕ) (y : ℕ) := (range N).filter (fun i => g i=y)
def avg (N : ℕ) (g : ℕ → ℕ) (X : Row) (i : ℕ) := mean X (block N g (g i))
def energy (N : ℕ) (g : ℕ → ℕ) (X : Row) : ℚ := ∑ i ∈ range N, avg N g X i ^ 2
def Refines (g h : ℕ → ℕ) := ∀ i j, h i=h j → g i=g j

variable {N : ℕ} {g h : ℕ → ℕ} {X J : Row}

lemma flag_bounds (X : Row) (i : ℕ) : 0 ≤ flag X i ∧ flag X i ≤ 1 := by
  unfold flag
  split <;> norm_num

lemma total_mean (X J : Row) : (#J : ℚ) * mean X J = ∑ i ∈ J, flag X i := by
  by_cases he : J.Nonempty
  · rw [mul_comm,mean,div_mul_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr (card_pos.mpr he)))]
  simp [not_nonempty_iff_eq_empty.mp he]

lemma mean_bounds (X J : Row) : 0 ≤ mean X J ∧ mean X J ≤ 1 := by
  by_cases he : J.Nonempty
  · have lo : 0 ≤ ∑ i ∈ J, flag X i := sum_nonneg (fun i _ => (flag_bounds X i).1)
    have hi := sum_le_card_nsmul J (flag X) 1 (fun i _ => (flag_bounds X i).2)
    rw [nsmul_eq_mul,mul_one] at hi
    have hh := (Nat.cast_pos.mpr (card_pos.mpr he) : (0:ℚ)<#J)
    unfold mean
    exact ⟨div_nonneg lo hh.le,(div_le_iff₀ hh).mpr (by rwa [one_mul])⟩
  simp [mean,not_nonempty_iff_eq_empty.mp he]

lemma mean_eq (X J : Row) : mean X J = (#(J ∩ X) : ℚ) / #J := by
  have eq : J ∩ X = J.filter (fun i => i ∈ X) := by ext; simp
  rw [eq,mean]
  simp [flag,← sum_filter,eq]

lemma fibre_sum (N) (g : ℕ → ℕ) (X : Row) (y : ℕ) :
    (∑ i ∈ block N g y, avg N g X i) = ∑ i ∈ block N g y, flag X i := by
  rw [sum_congr (g := fun _ => mean X (block N g y)) rfl
    (fun i hi => by rw [avg,(mem_filter.mp hi).2]),sum_const,nsmul_eq_mul,total_mean]

lemma cancel (N) (g : ℕ → ℕ) (X : Row) (f : ℕ → ℚ)
    (same : ∀ i j, g i=g j → f i=f j) :
    (∑ i ∈ range N, f i * (flag X i - avg N g X i)) = 0 := by
  have maps : ∀ i ∈ range N, g i ∈ (range N).image g := fun _ hi => mem_image_of_mem g hi
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_eq_zero
  intro y hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hy
  change (∑ i ∈ block N g (g a), f i * _) = 0
  rw [sum_congr (g := fun i => f a * (flag X i - avg N g X i)) rfl
    (fun i hi => by rw [same i a (mem_filter.mp hi).2]),← mul_sum,sum_sub_distrib,
    fibre_sum,sub_self,mul_zero]

lemma restricted (X J : Row) (s : J ⊆ range N)
    (hJ : ∀ i ∈ J, ∀ j ∈ range N, g i=g j → j ∈ J) :
    (∑ i ∈ J, (flag X i - avg N g X i)) = 0 := by
  have same : ∀ i j, g i=g j → (if g i ∈ J.image g then (1:ℚ) else 0) =
      (if g j ∈ J.image g then 1 else 0) := by intros i j e;rw [e]
  have h := cancel N g X (fun i => if g i ∈ J.image g then 1 else 0) same
  have e : (range N).filter (fun i => g i ∈ J.image g) = J := by
    ext i
    rw [mem_filter]
    constructor
    · rintro ⟨hi,hm⟩
      obtain ⟨j,hj,t⟩ := mem_image.mp hm
      exact hJ _ hj _ hi t
    exact fun hi => ⟨s hi,mem_image_of_mem g hi⟩
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,e] at h
  exact h

lemma energy_step (ref : Refines g h) (X : Row) (N : ℕ) :
    energy N h X - energy N g X =
    ∑ i ∈ range N, (avg N h X i - avg N g X i)^2 := by
  have f : ∀ i j, g i=g j → avg N g X i = avg N g X j := by intros i j e;rw [avg,avg,e]
  have a := cancel N g X (avg N g X) f
  have b := cancel N h X (avg N g X) (fun i j e => f i j (ref i j e))
  have t : (∑ i ∈ range N, (avg N h X i - avg N g X i)^2) =
      energy N h X - energy N g X - 2 * ((∑ i ∈ range N, avg N g X i * (flag X i-avg N g X i)) -
      ∑ i ∈ range N, avg N g X i * (flag X i-avg N h X i)) := by
    unfold energy
    rw [← sum_sub_distrib,← sum_sub_distrib, mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [t,a,b];ring

lemma energy_bounds (N) (g : ℕ → ℕ) (X : Row) :
    0 ≤ energy N g X ∧ energy N g X ≤ (N:ℚ) := by
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  have c (i) : avg N g X i ^ 2 ≤ 1 := by
    have a : 0 ≤ avg N g X i ∧ avg N g X i ≤ 1 := mean_bounds _ _
    nlinarith [a.1,a.2]
  simpa [energy] using sum_le_card_nsmul (range N) (fun i => avg N g X i ^ 2) 1 (fun i _ => c i)

lemma square_est (J : Row) (f : ℕ → ℚ) (e : ℚ)
    (he : 0 ≤ e) (h : (#J : ℚ) ≤ 2*e*|∑ i ∈ J, f i|) :
    (#J : ℚ) ≤ 4*e^2*(∑ i ∈ J, f i ^ 2) := by
  have h₁ := h.trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
    (by linarith : 0 ≤ 2*e))
  have h₂ := sum_le_sum (s:=J) (f:=fun i => 4*e*|f i|)
    (g:=fun i => 1 + 4*e^2*f i^2) (fun i _ => by
      have t := sq_nonneg (1-2*e*|f i|)
      have w : (2*e*|f i|)^2=4*e^2*(f i)^2 := by
        rcases le_total 0 (f i) with r|r
        · rw [abs_of_nonneg r];ring
        · rw [abs_of_nonpos r];ring
      change 4*e*|f i| ≤ 1+4*e^2*f i^2
      rw [show (1-2*e*|f i|)^2 = 1+(2*e*|f i|)^2-4*e*|f i| by ring,w] at t
      exact sub_nonneg.mp t)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at h₂
  linarith
end CycleLengths.Mesh
