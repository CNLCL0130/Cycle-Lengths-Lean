import Mathlib.Algebra.Order.Ring.Abs
import CycleLengths.Energy

namespace CycleLengths.Mesh
open Finset
/-- Number cells from the right so cuts on the left round down. -/
def label (N q i : ℕ) := (N-1-i)*q/N
def Interval (I : Row) : Prop := ∃ a b : ℕ, I = Ico a b
variable {N q r i j : ℕ} {J : Row}

lemma nested (N q b : ℕ) (hb : 0 < b) : Refines (label N q) (label N (q*b)) := by
  have h (i) : label N (q*b) i / b = label N q i := by
    unfold label
    rw [Nat.div_div_eq_div_mul,← Nat.mul_assoc,Nat.mul_comm N b,Nat.mul_comm _ b,
      Nat.mul_div_mul_left _ _ hb]
  intro i j eq
  rw [← h i,← h j,eq]

lemma nearby (hn : 0<N) (hr : 0<r) (hi : i<N) (hj : j<N)
    (e : label N r i = label N r j) : j ≤ i+(N-1)/r := by
  by_cases h : j ≤ i
  · exact h.trans (Nat.le_add_right _ _)
  have a := Nat.lt_mul_div_succ ((N-1-i)*r) hn
  have b := Nat.mul_div_le ((N-1-j)*r) N
  unfold label at e
  rw [e,Nat.mul_add,Nat.mul_one] at a
  have c : (N-1-i)*r = (N-1-j)*r+(j-i)*r := by
    rw [← Nat.add_mul,show N-1-j+(j-i)=N-1-i by omega]
  have d : j-i ≤ (N-1)/r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  omega

lemma trimmed (hn : 0<N) (hr : 0<r) (J : Row) (int : Interval J) (sub : J ⊆ range N) :
    ∃ K ⊆ J, #(J \ K) ≤ 2*((N-1)/r) ∧
      ∀ i ∈ K, ∀ j ∈ range N, label N r i=label N r j → j ∈ K := by
  classical
  let K := J.filter fun i => ∀ j ∈ range N, label N r i=label N r j → j ∈ J
  refine ⟨K,filter_subset _ _,?_,?_⟩
  · obtain ⟨a,b,eq⟩ := int
    let d := (N-1)/r
    have s : J \ K ⊆ Ico a (a+d) ∪ Ico (b-d) b := by
      intro i hi
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      have t : i<N := mem_range.mp (sub u)
      have p := mem_Ico.mp (show i ∈ Ico a b by rwa [← eq])
      have w : ¬ ∀ j ∈ range N, label N r i=label N r j → j ∈ J :=
        fun g => v (mem_filter.mpr ⟨u,g⟩)
      push_neg at w
      obtain ⟨j,hj,e,ne⟩ := w
      rw [eq,mem_Ico] at ne
      have := nearby hn hr t (mem_range.mp hj) e
      have := nearby hn hr (mem_range.mp hj) t e.symm
      rw [mem_union,mem_Ico,mem_Ico]
      unfold d
      omega
    have := (card_le_card s).trans (card_union_le _ _)
    rw [Nat.card_Ico,Nat.card_Ico] at this
    unfold d at this
    omega
  intro i hi j hj e
  have h := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨h j hj e,fun k hk v => h k hk (e.trans v)⟩

lemma residual (hn : 0<N) (hr : 0<r) (X : Row) (int : Interval J) (sub : J ⊆ range N) :
    |∑ i ∈ J, (flag X i - avg N (label N r) X i)| ≤ 2*(((N-1)/r : ℕ):ℚ) := by
  obtain ⟨K,s,small,whole⟩ := trimmed hn hr J int sub
  have zero := restricted (g := label N r) X K (Subset.trans s sub) whole
  let f := fun i => flag X i - avg N (label N r) X i
  have one (i : ℕ) : |f i| ≤ 1 := by
    have u := flag_bounds X i
    have v : 0 ≤ avg N (label N r) X i ∧ avg N (label N r) X i ≤ 1 := mean_bounds _ _
    unfold f
    rw [abs_sub_le_iff]
    constructor <;> linarith [u.1,u.2,v.1,v.2]
  change |∑ i ∈ J, f i| ≤ _
  rw [← sum_sdiff s,show (∑ i ∈ K, f i) = 0 from zero,add_zero]
  apply (abs_sum_le_sum_abs _ _).trans
  have h := sum_le_card_nsmul (J \ K) (fun i => |f i|) 1 (fun i _ => one i)
  rw [nsmul_eq_mul,mul_one] at h
  apply h.trans
  exact_mod_cast small

def Bad (N q e u : ℕ) (X J : Row) : Prop :=
  J ⊆ range N ∧ Interval J ∧ N ≤ u*#J ∧
    ∃ y, J ⊆ block N (label N q) y ∧
      1 < (e:ℚ) * |mean X J - mean X (block N (label N q) y)|

lemma deviation {e u : ℕ} {X : Row} (hn : 0<N) (bad : Bad N q e u X J) :
    (#J:ℚ) < e * |∑ i ∈ J, (flag X i - avg N (label N q) X i)| := by
  obtain ⟨_,_,big,y,sub,h⟩ := bad
  have pos : 0 < #J := by
    by_contra! neg
    rw [Nat.eq_zero_of_le_zero neg,Nat.mul_zero] at big
    omega
  let b := block N (label N q) y
  have hh : (∑ i ∈ J, (flag X i - avg N (label N q) X i)) =
      (#J:ℚ) * (mean X J-mean X b) := by
    rw [sum_sub_distrib, mul_sub, total_mean]
    rw [sum_congr (s₁:=J) (f:=avg N (label N q) X) (g:=fun _ => mean X b) rfl
      (fun i hi => by rw [avg,(mem_filter.mp (sub hi)).2]),sum_const,nsmul_eq_mul]
  have p : (0:ℚ) < #J := Nat.cast_pos.mpr pos
  rw [hh,abs_mul,abs_of_pos p,mul_left_comm]
  simpa [b] using mul_lt_mul_of_pos_left h p

lemma local_step {e u : ℕ} {X : Row} (hn : 0<N) (hu : 0<u)
    (hr : 4*e*u ≤ r) (rp : 0<r) (bad : Bad N q e u X J) :
    (#J:ℚ) ≤ 4*(e:ℚ)^2 * ∑ i ∈ J, (avg N (label N r) X i - avg N (label N q) X i)^2 := by
  have big := deviation hn bad
  obtain ⟨s,int,size,_⟩ := bad
  have small : 4*e*((N-1)/r) ≤ #J := by
    rw [Nat.mul_comm] at size
    apply Nat.le_of_mul_le_mul_right _ hu
    rw [Nat.mul_right_comm]
    exact ((Nat.mul_le_mul_right _ hr).trans (Nat.mul_div_le _ _)).trans
      ((Nat.sub_le _ _).trans size)
  have cast : 4*(e:ℚ)*(((N-1)/r:ℕ):ℚ) ≤ (#J:ℚ) := by exact_mod_cast small
  have t := residual hn rp X int s
  have z : (0:ℚ) ≤ e := by exact_mod_cast Nat.zero_le e
  have w := mul_le_mul_of_nonneg_left t z
  let D := fun i => avg N (label N r) X i - avg N (label N q) X i
  let F := fun i => flag X i - avg N (label N r) X i
  have eq : (∑ i ∈ J, (flag X i - avg N (label N q) X i)) =
      ∑ i ∈ J, F i + ∑ i ∈ J, D i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold F D;ring
  rw [eq] at big
  have lt := big.trans_le (mul_le_mul_of_nonneg_left (abs_add_le _ _) z)
  rw [mul_add] at lt
  change (e:ℚ) * |∑ i ∈ J, F i| ≤ _ at w
  apply square_est J D e z
  linarith
end CycleLengths.Mesh
