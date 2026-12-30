import CycleLengths.OpenTour
namespace CycleLengths.Example
open Finset SimpleGraph
variable {n a b i j k l x y z m s r p u : ℕ} {f h : ℕ → ℕ} {R : ℕ → ℕ → Prop}
  {G : SimpleGraph (Fin (n+1))} {C : RingOrder G l}

def Wall (R : ℕ → ℕ → Prop) (z : ℕ) :=
  ∀ x y, R x y → ¬(x<z ∧ z<y) ∧ ¬(y<z ∧ z<x)

lemma Wall.side (w : Wall R z) (u : StepsIn R f l) (b : j ≤ l) (a : i ≤ j)
    (nz : ∀ k, i ≤ k → k ≤ j → f k ≠ z) : f i<z ↔ f j<z := by
  induction j,a using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    have r := ih (by omega) (fun k x y => nz k x (by omega))
    have t := nz j le (by omega)
    have v := nz (j+1) (by omega) le_rfl
    apply r.trans
    rcases u j b with e|e <;> have := w _ _ e <;> omega

lemma Wall.constant (w : Wall R z) (u : StepsIn R f l) (v : Tour n l f) (eq : f 0=f l)
    (a : i<l) (b : f i ≠ z) (c : j<l) (d : f j ≠ z) : f i<z ↔ f j<z := by
  by_cases y : ∃ t<l, f t=z
  · obtain ⟨t,h,r⟩ := y
    have only {k} (x : k<l) (g : k ≠ t) : f k ≠ z :=
      fun e => g (v.inj _ _ x h (e.trans r.symm))
    by_cases zero : t=0
    · subst t
      have bi : 1 ≤ i := Nat.pos_of_ne_zero (fun e => b (e ▸ r))
      have bj : 1 ≤ j := Nat.pos_of_ne_zero (fun e => d (e ▸ r))
      have e := w.side u a.le bi (fun k l m => only (by omega) (by omega))
      exact e.symm.trans (w.side u c.le bj (fun k l m => only (by omega) (by omega)))
    have side {k} (x : k<l) (g : f k ≠ z) : f 0<z ↔ f k<z := by
      have ne : k ≠ t := fun e => g (e ▸ r)
      rcases lt_or_gt_of_ne ne with y|y
      · exact w.side u x.le (Nat.zero_le _) (fun i _ e => only (by omega) (by omega))
      rw [eq]
      apply Iff.symm
      apply w.side u le_rfl x.le
      intro i p q
      rcases q.eq_or_lt with rfl|o
      · rw [← eq];exact only (by omega) (Ne.symm zero)
      exact only o (by omega)
    exact (side a b).symm.trans (side c d)
  push_neg at y
  exact (w.side u a.le (Nat.zero_le _) (fun k _ e => y _ (by omega))).symm.trans
    (w.side u c.le (Nat.zero_le _) (fun k _ e => y _ (by omega)))

def BoundedBlocks (n r : ℕ) (R : ℕ → ℕ → Prop) :=
  ∀ x y, x+r ≤ y → y ≤ n → ∃ z, x<z ∧ z<y ∧ Wall R z

lemma BoundedBlocks.count (w : BoundedBlocks n r R) (u : StepsIn R f l) (v : Tour n l f)
    (eq : f 0=f l) : l ≤ r := by
  have ne : (range l).Nonempty := ⟨0,mem_range.mpr (by have := v.pos;omega)⟩
  obtain ⟨i,hi,a⟩ := exists_min_image _ f ne
  have sub : (range l).image f ⊆ Ico (f i) (f i+r) := by
    intro y h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    refine mem_Ico.mpr ⟨a _ hj,?_⟩
    by_contra! g
    obtain ⟨z,x,y,b⟩ := w _ _ g (v.fit _)
    exact (not_le_of_gt y) (((b.constant u v eq (mem_range.mp hi) x.ne
      (mem_range.mp hj) y.ne').mp x).le)
  have h := card_le_card sub
  rw [card_image_of_injOn (fun _ x _ y => v.inj _ _ (mem_range.mp x) (mem_range.mp y)),
    card_range,Nat.card_Ico] at h
  omega
end CycleLengths.Example
