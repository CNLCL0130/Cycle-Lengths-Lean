import CycleLengths.Split
import CycleLengths.Residues
open SimpleGraph Finset
open scoped Pointwise

namespace CycleLengths.Segment
universe u
variable {V : Type u} {G : SimpleGraph V} {n L : ℕ}

lemma at_least_two (P : Segment G n) (h : 0 < #P.vertices) : 2 ≤ #P.savings := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  obtain ⟨i,hi,_⟩ := mem_biUnion.mp hx
  have c := valid _ hi
  have l : 0 < gain i := by have := c.1;unfold gain;omega
  have s : ({0,gain i} : Finset ℕ) ⊆ P.savings :=
    insert_subset P.zero (singleton_subset_iff.mpr (single c))
  have t := card_le_card s
  rwa [card_pair l.ne] at t

lemma arithmetic {m k p q : ℕ} (l : 1 ≤ L) (pp : 2 ≤ p)
    (bad : 200*(L*p) < m+300*L)
    (cut : m ≤ 2*(k+L*p)+1)
    (ih : 0 < k → k+300*L ≤ 200*(L*q)) : 16*p < k ∧ 2*p+3 < 5*q := by
  have u : 2*L ≤ L*p := by rw [Nat.mul_comm 2];exact Nat.mul_le_mul_left _ pp
  have v : p ≤ L*p := by simpa using Nat.mul_le_mul_right p l
  have low : 16*p < k := by omega
  have := ih (by omega)
  refine ⟨low,(Nat.mul_lt_mul_left l).mp ?_⟩
  rw [Nat.mul_add, Nat.mul_left_comm L 2,Nat.mul_left_comm L 5,Nat.mul_comm L 3]
  omega

lemma contradiction {a b : ℕ} (A : Segment G a) (B : Segment G b) (S : Finset ℕ)
    (s : A.savings+B.savings ⊆ S)
    (ca : 16*#S < #A.vertices) (cb : 16*#S < #B.vertices)
    (la : 2*#S+3 < 5 * #A.savings) (lb : 2*#S+3 < 5 * #B.savings)
    (maxA : B.longestSaving ≤ A.longestSaving) : False := by
  have big := A.quarter (S := A.chords) (fun i h => valid i h)
  change #A.vertices ≤ 4*A.longestSaving at big
  have mem : A.longestSaving ∈ A.savings := by
    have e := max'_mem _ (show A.savings.Nonempty from ⟨0,A.zero⟩)
    have eq : A.longestSaving = A.savings.max' ⟨0,A.zero⟩ :=
      Nat.le_antisymm (Finset.sup_le (f := id) (fun i hi => le_max' _ i hi)) (le_max e)
    rwa [eq]
  have pos := (lemma3_4 B (by change 0 < #B.vertices;omega)).1
  have high : 2 < B.modulus := force_modulus A.zero B.zero mem s
    (fun _ h => le_max h) (fun _ h => (le_max h).trans maxA)
    (by omega) (by omega) lb pos
  have count := (large_gcd (P := B) (S := B.chords) (fun i h => valid i h) high).2
  change #B.vertices ≤ 4*(#B.savings-1) at count
  have sub : B.savings ⊆ S := fun y hy => s (by simpa using add_mem_add A.zero hy)
  have := card_le_card sub
  omega

theorem charge (l : 1 ≤ L) (links : LinkBound.{u} L) (P : Segment G n)
    (pos : 0 < #P.vertices) : #P.vertices + 300*L ≤ 200*(L * #P.savings) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! bad
    obtain ⟨t,h,a,b⟩ := P.split_bound links pos
    have pp := at_least_two P pos
    obtain ⟨ca,la⟩ := arithmetic l pp bad a (ih t h (P.front h))
    obtain ⟨cb,lb⟩ := arithmetic l pp bad b (ih (n-t-1) (by omega) (P.back h))
    have su := P.sum_subset h
    rcases le_total (P.back h).longestSaving (P.front h).longestSaving with u|u
    · exact contradiction _ _ _ su ca cb la lb u
    rw [add_comm] at su
    exact contradiction _ _ _ su cb ca lb la u

theorem lemma2_2_of_lemma2_1 (links : Lemma2_1.{u}) : Lemma2_2.{u} := by
  obtain ⟨L,hl,lk⟩ := links
  refine ⟨200*L,by omega,?_⟩
  intro V G n P
  change #P.vertices ≤ _
  by_cases ok : 0 < #P.vertices
  · have h := charge hl lk P ok
    have := at_least_two P ok
    rw [Nat.mul_assoc,Nat.mul_sub,Nat.mul_one]
    omega
  omega
end CycleLengths.Segment
