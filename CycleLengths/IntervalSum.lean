import CycleLengths.Holes
namespace CycleLengths.Dense
open Finset
open scoped Pointwise
variable {ι : Type*} {I : Finset ι} {U : ι → Finset ℕ}
  {h g d t : ℕ} {A : Finset ℕ}

def margin (g : ℕ) := 16*g*g

lemma long_range (gp : 0<g) (r : ∀ i ∈ I, Rich g h 1 (U i)) (big : margin g ≤ #I) :
    2*(4*g*h) ≤ total I U := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<2) gp)
  calc
    _ = margin g*h := by unfold margin;ring
    _ ≤ #I*h := Nat.mul_le_mul_right _ big
    _ ≤ _ := total_lower r

lemma coprime (gp : 0<g) (r : ∀ i ∈ I, Rich g h 1 (U i))
    (l : margin g*h ≤ t) (u : t+margin g*h ≤ total I U) :
    t ∈ ∑ i ∈ I, U i := by
  classical
  have hi := total_upper r
  by_cases hp : h=0
  · rw [hp,Nat.mul_zero] at hi
    rw [show t=0 by omega]
    exact sum_zero (fun _ hx => (r _ hx).1)
  have many : margin g + margin g ≤ #I :=
    Nat.le_of_mul_le_mul_right (by rw [Nat.add_mul];omega) (by omega : 0<h)
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show margin g ≤ #I by omega)
  have n := card_sdiff_add_card_eq_card sub
  have a : ∀ i ∈ I \ S, Rich g h 1 (U i) := fun _ hi => r _ (mem_sdiff.mp hi).1
  have b : ∀ i ∈ S, Rich g h 1 (U i) := fun _ hi => r _ (sub hi)
  have le : 2*(4*g*h) ≤ margin g*h := by
    have g2 := Nat.le_mul_of_pos_right g gp
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    unfold margin
    rw [Nat.mul_assoc]
    omega
  have eq : total (I \ S) U + total S U = total I U := sum_sdiff sub
  rw [← sum_sdiff (f:=U) sub]
  exact interval_inside (fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (sum_upper hx)))
    (fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (sum_upper hx))) (missing gp a) (missing gp b)
    (long_range gp a (by omega)) (long_range gp b sz.ge) (le.trans l) (by omega)

def normalizeSet (d : ℕ) (A : Finset ℕ) := A.image (fun x => x/d)

lemma restore (r : Rich g h d A) {x : ℕ} (hx : x ∈ normalizeSet d A) : d*x ∈ A := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have v : d ∣ y := r.2.1 ▸ gcd_dvd (f:=id) hy
  rwa [Nat.mul_div_cancel' v]

lemma normalize (dp : 0<d) (r : Rich g h d A) :
    Rich g (h/d) 1 (normalizeSet d A) ∧ top A = d * top (normalizeSet d A) := by
  have div (x : ℕ) (hx : x ∈ A) : d ∣ x := r.2.1 ▸ gcd_dvd (f:=id) hx
  have eq (x : ℕ) (hx : x ∈ A) : d*(x/d)=x := Nat.mul_div_cancel' (div x hx)
  have card : #(normalizeSet d A) = #A := by
    apply card_image_of_injOn
    intro x hx y hy e
    exact (eq x hx).symm.trans ((congrArg (d*·) e).trans (eq y hy))
  have gcd : (normalizeSet d A).gcd id = 1 := by
    have v : d*1=d*(normalizeSet d A).gcd id := by
      rw [mul_one,normalizeSet,gcd_image]
      have c := gcd_mul_left (s:=A) (f:=id ∘ (fun x : ℕ => x/d)) (a:=d)
      rw [show _root_.normalize d = d by simp] at c
      rw [← c]
      exact r.2.1.symm.trans (gcd_congr rfl (fun x hx => (eq x hx).symm))
    exact (Nat.eq_of_mul_eq_mul_left dp v).symm
  have z : 0 ∈ normalizeSet d A := mem_image.mpr ⟨0,r.1,Nat.zero_div _⟩
  have top_eq : top A = d * top (normalizeSet d A) := by
    apply le_antisymm
    · have le := le_top (show top A/d ∈ normalizeSet d A from
        mem_image.mpr ⟨top A,top_mem r.1,rfl⟩)
      have l := Nat.mul_le_mul_left d le
      rwa [eq _ (top_mem r.1)] at l
    exact le_top (restore r (top_mem z))
  refine ⟨⟨z,gcd,?_,?_⟩,top_eq⟩
  · rw [card]; exact (Nat.div_le_self _ _).trans r.2.2.1
  exact (Nat.le_div_iff_mul_le dp).mpr (by rw [Nat.mul_comm,← top_eq];exact r.2.2.2)

lemma lift_sum (r : ∀ i ∈ I, Rich g h d (U i))
    (ht : t ∈ ∑ i ∈ I, normalizeSet d (U i)) : d*t ∈ ∑ i ∈ I, U i := by
  classical
  induction I using Finset.induction_on generalizing t with
  | empty =>
    have e : t=0 := by simpa using ht
    simp [e]
  | @insert i I out ih =>
    rw [sum_insert out] at ht ⊢
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp ht
    rw [Nat.mul_add]
    exact add_mem_add (restore (r _ (mem_insert_self _ _)) hx)
      (ih (fun _ e => r _ (mem_insert_of_mem e)) hy)

/-- The interval in the sumset, with γ = 1/g and explicit margin 16g²h. -/
theorem interval_sum (gp : 0<g) (dp : 0<d) (r : ∀ i ∈ I, Rich g h d (U i))
    (div : d ∣ t) (l : margin g*h ≤ t) (u : t+margin g*h ≤ total I U) :
    t ∈ ∑ i ∈ I, U i := by
  obtain ⟨z,rfl⟩ := div
  let F := fun i => normalizeSet d (U i)
  have q : ∀ i ∈ I, Rich g (h/d) 1 (F i) := fun i hi => (normalize dp (r _ hi)).1
  have eq : total I U = d*total I F := by
    unfold total
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun _ hi => (normalize dp (r _ hi)).2)
  have le : d*(margin g*(h/d)) ≤ margin g*h := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  apply lift_sum r
  apply coprime gp q
  · exact Nat.le_of_mul_le_mul_left (le.trans l) dp
  apply Nat.le_of_mul_le_mul_left _ dp
  rw [Nat.mul_add,← eq]
  exact (Nat.add_le_add_left le _).trans u
end CycleLengths.Dense
