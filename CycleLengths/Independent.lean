import CycleLengths.RibbonDetour
namespace CycleLengths.Shorten
open Finset Mesh
variable {S A Z : Row} {f : ℕ → ℕ} {d k n a b x y : ℕ}

lemma edge_eq : edge a b=edge x y ↔ a=x ∧ b=y ∨ a=y ∧ b=x := by
  simp only [edge,Prod.mk.injEq]
  omega

lemma arrow_start (h : edge a b=arrow f x) : a=x ∨ b=x := by
  rcases edge_eq.mp h with h|h
  · exact .inl h.1
  exact .inr h.2

def meetAt (Z : Row) (f : ℕ → ℕ) (x : ℕ) :=
  (Z ∩ {x}) ∪ heads Z f {x}

lemma meetAt_mem : y ∈ meetAt Z f x ↔ y ∈ Z ∧ (y=x ∨ f y=x) := by
  simp only [meetAt,heads,mem_union,mem_inter,mem_singleton,mem_filter]
  tauto

lemma meetAt_cap (cap : ∀ i, #(heads Z f {i}) ≤ d) (i : ℕ) : #(meetAt Z f i) ≤ d+1 := by
  have a : #(Z ∩ {i}) ≤ 1 := (card_le_card inter_subset_right).trans (card_singleton _).le
  exact (card_union_le _ _).trans (by have := cap i;omega)

def Independent (A : Row) (f : ℕ → ℕ) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ v, (v=i ∨ v=f i) → (v=j ∨ v=f j) → False

theorem independent (cap : ∀ i, #(heads Z f {i}) ≤ d)
    (s : S ⊆ Z) (big : k*(2*(d+1)) ≤ #S) : ∃ A ⊆ S, k ≤ #A ∧ Independent A f := by
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,Nat.zero_le _,by simp [Independent]⟩
  | succ k ih =>
    rw [Nat.succ_mul] at big
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #S by omega)
    let C := meetAt Z f i ∪ meetAt Z f (f i)
    let B := S \ C
    have cb : #C ≤ 2*(d+1) :=
      (card_union_le _ _).trans (by have := meetAt_cap cap i;have := meetAt_cap cap (f i);omega)
    have t : B ⊆ S := sdiff_subset
    have size : k*(2*(d+1)) ≤ #B := by
      have v : #(S \ B) ≤ #C := remove_cost S C
      have := card_sdiff_add_card_eq_card t
      omega
    obtain ⟨A,u,l,q⟩ := ih (Subset.trans t s) size
    have notin : i ∉ A := fun g => (mem_sdiff.mp (u g)).2
      (mem_union_left _ (meetAt_mem.mpr ⟨s hi,.inl rfl⟩))
    have no (j) (hj : j ∈ A) (v : ℕ) (a : v=i ∨ v=f i) (b : v=j ∨ v=f j) : False := by
      have e := u hj
      have p : j ∈ meetAt Z f v := meetAt_mem.mpr ⟨s (t e),b.imp Eq.symm Eq.symm⟩
      exact (mem_sdiff.mp e).2 (a.elim (fun z => mem_union_left _ (z ▸ p))
        (fun z => mem_union_right _ (z ▸ p)))
    refine ⟨insert i A,insert_subset hi (Subset.trans u t),by rw [card_insert_of_not_mem notin];omega,?_⟩
    intro a ha b hb ne v e f
    rcases mem_insert.mp ha with rfl|p <;> rcases mem_insert.mp hb with rfl|r
    · contradiction
    · exact no _ r _ e f
    · exact no _ p _ f e
    exact q _ p _ r ne _ e f

lemma Independent.inj {u v : ℕ → ℕ} (m : Independent A f)
    (e : ∀ i ∈ A, edge (u i) (v i)=arrow f i) : Set.InjOn u ↑A ∧ Set.InjOn v ↑A := by
  have t (i) (hi : i ∈ A) : (u i=i ∨ u i=f i) ∧ (v i=i ∨ v i=f i) := by
    have := edge_eq.mp (e i hi)
    tauto
  constructor
  · intro i hi j hj eq
    exact by_contra fun ne => m i hi j hj ne (u i) (t _ hi).1 (eq.symm ▸ (t _ hj).1)
  intro i hi j hj eq
  exact by_contra fun ne => m i hi j hj ne (v i) (t _ hi).2 (eq.symm ▸ (t _ hj).2)
end CycleLengths.Shorten
