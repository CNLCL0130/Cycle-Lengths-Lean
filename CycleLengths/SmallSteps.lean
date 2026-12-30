import CycleLengths.TranslationLoss
namespace CycleLengths.Shorten
open Finset Mesh Raise
variable {U : ℕ → ℕ → Prop} {a b x y z H k i j : ℕ} {D R : Row}

lemma levels {f : ℕ → ℕ} (start : f 0=0) (step : ∀ i, f (i+1) ≤ f i+1)
    (hi : k ≤ f j) : ∃ x ≤ j, f x=k := by
  induction j with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ j ih =>
    by_cases low : k ≤ f j
    · obtain ⟨x,h,e⟩ := ih low
      exact ⟨x,by omega,e⟩
    have := step j
    exact ⟨j+1,le_rfl,by omega⟩

/-- The sets of neighbours at every third distance from 0 are disjoint. -/
lemma diameter {f : ℕ → ℕ} (start : f 0=0) (step : ∀ i, f (i+1) ≤ f i+1)
    (jump : ∀ i, ∀ d ∈ D, f (i+d) ≤ f i+1 ∧ f i ≤ f (i+d)+1)
    (short : ∀ x ∈ D, x ≤ H) (dense : 2*H+1<k*#D) (lo : j ≤ H) :
    f j ≤ 3*k := by
  by_contra! far
  have ex (i) (hi : i ∈ range k) := levels start step (j:=j) (k:=3*i)
    (by have := mem_range.mp hi;omega)
  choose! v l eq using ex
  let F := fun i => slide (v i) D
  have dis : (range k:Set ℕ).PairwiseDisjoint F := by
    intro i hi a ha ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,e⟩ := mem_image.mp hy
    have t := jump (v a) q hq
    rw [e] at t
    have := jump (v i) p hp
    have := eq i hi
    have := eq a ha
    omega
  have sub : (range k).biUnion F ⊆ range (2*H+1) := by
    intro x hx
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp m
    have := l i hi
    have := short d hd
    exact mem_range.mpr (by omega)
  have v := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl (fun i _ => slide_size _ D),sum_const,smul_eq_mul,
    card_range,card_range] at v
  omega

def Two (U : ℕ → ℕ → Prop) (i : ℕ) := Word U (2*i) 0 2

theorem short_word (one : Two U 1) (gen : ∀ x ∈ D, Two U x)
    (short : ∀ x ∈ D, x ≤ H) (dense : 2*H+1<k*#D) (lo : j ≤ H) :
    Word U (2*j) 0 (6*k) := by
  classical
  have ex (i) : ∃ t : ℕ, Word U (2*i) 0 (2*t) := by
    induction i with
    | zero => exact ⟨0,Word.nil 0⟩
    | succ i ih =>
      obtain ⟨t,h⟩ := ih
      exact ⟨t+1,by rw [Nat.mul_succ,Nat.mul_succ]; exact h.plus one⟩
  let f := fun i => Nat.find (ex i)
  have info (i) : Word U (2*i) 0 (2*f i) := Nat.find_spec (ex i)
  have mn (i) {p} (h : Word U (2*i) 0 (2*p)) : f i ≤ p := Nat.find_min' (ex i) h
  have st : f 0=0 := Nat.eq_zero_of_le_zero (mn 0 (p:=0) (Word.nil 0))
  have plus (i d) (g : Two U d) : f (i+d) ≤ f i+1 := by
    apply mn
    rw [Nat.mul_add,Nat.mul_succ]
    exact (info i).plus g
  have jump (i) (d) (hd : d ∈ D) : f (i+d) ≤ f i+1 ∧ f i ≤ f (i+d)+1 := by
    refine ⟨plus i d (gen d hd),mn i ?_⟩
    rw [Nat.mul_succ]
    exact ((info (i+d)).plus (gen _ hd).rev).eq (by omega)
  have cap := diameter st (fun i => plus i 1 one) jump short dense lo
  exact (info j).increase (by omega)

theorem smooth_of_small (ne : R.Nonempty) (one : Two U 1) (gen : ∀ x ∈ D, Two U x)
    (short : ∀ x ∈ D, x ≤ H) (dense : 2*H+1<k*#D)
    (small : ∀ s t, U s t → 6*k*a*dist R s t ≤ #R) :
    Smooth R a H := by
  have p : 0<6*k := by
    have : 0<k := Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt dense)
    omega
  refine ⟨ne,?_⟩
  intro j lo
  have v := (short_word one gen short dense lo).loss small
  rw [dist_zero,Nat.mul_assoc (6*k)] at v
  exact Nat.le_of_mul_le_mul_left v p
end CycleLengths.Shorten
