import CycleLengths.GrowChoices
import CycleLengths.PairBound
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {U : ℕ → ℕ → Prop} {i j k l x y z r s t u v w : ℕ}

def apart (i j : ℕ) := i-j+(j-i)

lemma overlap (a : i ≤ j) (b : k ≤ l) :
    apart i l+apart j k=apart i k+apart j l+2*(min j l-max i k) := by
  unfold apart;omega

/-- Rectangle identity for the four middle choices, with edge distances. -/
theorem two_intersection {A B C D : ℤ} (a : i ≤ j) (b : k ≤ l)
    (ik : (r:ℤ)+apart i k=A+C) (il : (s:ℤ)+apart i l=A+D)
    (jk : (t:ℤ)+apart j k=B+C) (jl : (u:ℤ)+apart j l=B+D)
    (p : U r s) (q : U u t) : Two U (min j l-max i k) := by
  have := overlap a b
  exact ((Word.unit p).plus (Word.unit q)).eq (by omega)

/-- Ends on the second side. The two differences of the cross terms cancel. -/
theorem two_second {p q a b : ℕ} (ij : i ≤ j)
    (ap : a ≤ p) (aq : a ≤ q) (pb : p ≤ b) (qb : q ≤ b)
    (l : (r:ℤ)-s = (j:ℤ)-i+apart a q-apart a p)
    (m : (t:ℤ)-u = (j:ℤ)-i+apart b q-apart b p)
    (v : U r s) (w : U t u) : Two U (j-i) := by
  unfold apart at *
  exact ((Word.unit v).plus (Word.unit w)).eq (by omega)

lemma two_from_three (eq : x+z+2=w+y) (first : U r s) (last : U u v)
    (l : r+x=s+w) (m : u+z=v+y) : Two U 1 :=
  ((Word.unit first).plus (Word.unit last)).eq (by omega)

lemma five {I : Row} {f : ℕ → ℕ} (n : 5 ≤ #I) (inj : Set.InjOn f ↑I) :
    ∃ i ∈ I, ∃ j ∈ I, ∃ k ∈ I, i<j ∧ j<k ∧
      (f i < f j ∧ f j < f k ∨ f k < f j ∧ f j < f i) := by
  classical
  let g := fun j => (decide (∃ i ∈ I, i < j ∧ f i < f j),
    decide (∃ i ∈ I, i < j ∧ f j < f i))
  have ne : ¬ Set.InjOn g ↑I := by
    intro v
    have := card_le_univ (I.image g)
    rw [card_image_of_injOn v,Fintype.card_prod,Fintype.card_bool] at this
    omega
  unfold Set.InjOn at ne
  push_neg at ne
  obtain ⟨a,ha,b,hb,e,d⟩ := ne
  have run (j) (hj : j ∈ I) (k) (hk : k ∈ I) (lt : j<k) (eq : g j=g k) :
      ∃ i ∈ I, i < j ∧ (f i < f j ∧ f j < f k ∨ f k < f j ∧ f j < f i) := by
    have diff : f j ≠ f k := fun h => lt.ne (inj hj hk h)
    simp only [g,Prod.mk.injEq,decide_eq_decide] at eq
    rcases lt_or_gt_of_ne diff with u|u
    · obtain ⟨i,hi,l,v⟩ := eq.1.mpr ⟨j,hj,lt,u⟩
      exact ⟨i,hi,l,.inl ⟨v,u⟩⟩
    obtain ⟨i,hi,l,v⟩ := eq.2.mpr ⟨j,hj,lt,u⟩
    exact ⟨i,hi,l,.inr ⟨u,v⟩⟩
  rcases lt_or_gt_of_ne d with u|u
  · obtain ⟨i,hi,l,v⟩ := run _ ha _ hb u e
    exact ⟨i,hi,a,ha,b,hb,l,u,v⟩
  obtain ⟨i,hi,l,v⟩ := run _ hb _ ha u e.symm
  exact ⟨i,hi,b,hb,a,ha,l,u,v⟩
end CycleLengths.Shorten
