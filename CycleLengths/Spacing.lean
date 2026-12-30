import CycleLengths.Linear
import Mathlib.Data.Nat.Sqrt

namespace CycleLengths
open Finset SimpleGraph
universe u

def ceilRoot (n : ℕ) := Nat.sqrt (n-1)+1
lemma root_spec {n : ℕ} (hn : 0 < n) :
    (ceilRoot n - 1)^2 < n ∧ n ≤ ceilRoot n ^ 2 ∧ ceilRoot n ^ 2 ≤ 4*n := by
  have p := Nat.sqrt_le' (n-1)
  have q := Nat.lt_succ_sqrt' (n-1)
  have r := Nat.sqrt_le_self (n-1)
  unfold ceilRoot
  rw [Nat.add_sub_cancel]
  change n-1 < (Nat.sqrt (n-1)+1)^2 at q
  rw [Nat.add_comm _ 1,add_sq,one_pow, Nat.mul_one] at q
  rw [add_sq,one_pow,Nat.mul_one]
  omega

lemma large_fiber {A : Finset ℕ} {n D t : ℕ} (lo : n ≤ D * #A) (pos : 0 < t)
    (size : t^2 ≤ 4*n) (f : ℕ → ℕ) (hf : ∀ i ∈ A, f i < t) :
    ∃ j < t, t ≤ (4*D)*#(A.filter fun i => f i = j) := by
  obtain ⟨j,hj,m⟩ := exists_max_image (range t) (fun j => #(A.filter fun i => f i=j))
    ⟨0,mem_range.mpr pos⟩
  have g := card_le_mul_card_image_of_maps_to (fun i hi => mem_range.mpr (hf i hi)) _ m
  rw [card_range] at g
  refine ⟨j,mem_range.mp hj,Nat.le_of_mul_le_mul_right ?_ pos⟩
  rw [← pow_two]
  apply size.trans
  have l := Nat.mul_le_mul_left 4 (lo.trans (Nat.mul_le_mul_left D g))
  rwa [← Nat.mul_assoc,← Nat.mul_assoc] at l

def SquareRootBounds (D n : ℕ) (A : Finset ℕ) :=
  (∃ x : ℕ, 1 ≤ x ∧ ceilRoot n ≤ D * #(A ∩ Ico x (x + ceilRoot n))) ∧
  (∃ B ⊆ A, ceilRoot n ≤ D * #B ∧ ∀ i ∈ B, ∀ j ∈ B, i < j → i+ceilRoot n ≤ j)

theorem spacing {A : Finset ℕ} {n D : ℕ} (hn : 0 < n) (lo : n ≤ D * #A)
    (h : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n) : SquareRootBounds (4*D) n A := by
  let t := ceilRoot n
  have pos : 0 < t := Nat.succ_pos _
  obtain ⟨_,u,v⟩ := root_spec hn
  change n ≤ t^2 at u
  rw [pow_two] at u
  constructor
  · obtain ⟨j,_,le⟩ := large_fiber lo pos v (fun x => (x-1)/t) (by
      intro i hi
      have := h i hi
      exact (Nat.div_lt_iff_lt_mul pos).mpr (by omega))
    refine ⟨j*t+1,by omega,le.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
    intro x hx
    obtain ⟨e,r⟩ := mem_filter.mp hx
    have := h _ e
    have l := Nat.div_mul_le_self (x-1) t
    have w := Nat.lt_mul_div_succ (x-1) pos
    rw [r] at l w
    rw [Nat.mul_comm t,Nat.add_mul,Nat.one_mul] at w
    exact mem_inter.mpr ⟨e,mem_Ico.mpr (by change _ ∧ x < j*t+1+t;omega)⟩
  obtain ⟨k,_,le⟩ := large_fiber lo pos v (fun x => x%t) (fun x _ => Nat.mod_lt x pos)
  refine ⟨_,filter_subset _ _,le,?_⟩
  intro i hi j hj lt
  have eq : i ≡ j [MOD t] := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have := Nat.le_of_dvd (show 0 < j-i by omega) ((Nat.modEq_iff_dvd' lt.le).mp eq)
  change i+t ≤ j
  omega

theorem spacing_prescribed :
    ∃ D : ℕ, 0 < D ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.IsHamiltonian → 3 ≤ G.minDegree →
      ∀ x y, G.Adj x y → SquareRootBounds D (Fintype.card V) (through G x y) := by
  obtain ⟨D,p,h⟩ := prescribed.{u}
  refine ⟨4*D,by omega,?_⟩
  intro V _ _ G _ ham deg x y e
  classical
  apply spacing (Fintype.card_pos_iff.mpr ⟨x⟩) (h V G ham deg x y e)
  intro k hk
  obtain ⟨mem,z,w,cy,rfl,_⟩ := mem_filter.mp hk
  have := mem_range.mp (mem_filter.mp mem).1
  have := cy.three_le_length
  omega
end CycleLengths
