import CycleLengths.RefinedBoxes
import CycleLengths.Tiling
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι : Type*} {S : Finset ι} {X Y : ι → ℕ} {D E : Row}
  {q p n x y u : ℕ}

def ticks (n q : ℕ) := (range q).image fun i => (q-i)*n/q

lemma ticks_bound (n q : ℕ) : #(ticks n q) ≤ q := by
  exact card_image_le.trans (card_range _).le

lemma ticks_lt (h : 0<q) (a : x<n) (b : y<n) :
    level (ticks n q) x<level (ticks n q) y ↔ label n q y<label n q x := by
  have z := Nat.zero_lt_of_lt a
  rw [level_lt]
  constructor
  · rintro ⟨t,ht,l,r⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have := label_lt z h a (mem_range.mp hj).le
    have := label_lt z h b (mem_range.mp hj).le
    omega
  intro u
  have v := (label_lt z h a le_rfl).mpr (by simp)
  refine ⟨_,mem_image_of_mem _ (mem_range.mpr v),?_,(label_lt z h b v.le).mp u⟩
  exact lt_of_not_ge fun w => (lt_irrefl _) ((label_lt z h a v.le).mpr w)

lemma ticks_eq (h : 0<q) (a : x<n) (b : y<n) :
    level (ticks n q) x=level (ticks n q) y ↔ label n q x=label n q y := by
  have := ticks_lt h a b
  have := ticks_lt h b a
  omega

lemma refinement (hp : 0<p) (hq : 0<q) (step : p ∣ q) (a : x<n) (b : y<n)
    (u : level (ticks n q) x=level (ticks n q) y) :
    level (ticks n p) x=level (ticks n p) y := by
  obtain ⟨v,rfl⟩ := step
  exact (ticks_eq hp a b).mpr (nested n p v (Nat.pos_of_mul_pos_left hq) _ _ ((ticks_eq hq a b).mp u))

def Narrow (n : ℕ) (D : Row) (w : ℕ) :=
  ∀ x<n, ∀ y<n, level D x=level D y → y<x+w

lemma narrow (h : 0<q) (n : ℕ) : Narrow n (ticks n q) ((n-1)/q+1) := by
  intro i hi j hj e
  have := nearby (Nat.zero_lt_of_lt hi) h hi hj ((ticks_eq h hi hj).mp e)
  omega

lemma Narrow.resolve (h : Narrow n D u) (a : x<n) (b : y<n)
    (l : x+u ≤ y) : level D x<level D y :=
  lt_of_le_of_ne (level_mono _ (by omega)) (fun eq => not_le.mpr (h _ a _ b eq) l)

lemma Narrow.cell (h : Narrow n D u) (t) :
    #(Mesh.block n (level D) t) ≤ u := by
  let B := Mesh.block n (level D) t
  rcases B.eq_empty_or_nonempty with e|m
  · change #B ≤ u
    rw [e,card_empty];omega
  obtain ⟨i,hi,s⟩ := exists_min_image B id m
  have sub : B ⊆ Ico i (i+u) := by
    intro j hj
    obtain ⟨a,w⟩ := mem_filter.mp hj
    obtain ⟨b,r⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨s j hj,h _ (mem_range.mp b) _ (mem_range.mp a) (r.trans w.symm)⟩
  simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card sub

def regions (n : ℕ) (D E : Row) := E.biUnion (Mesh.block n (level D))

lemma region_mem (h : x<n) : x ∈ regions n D E ↔ level D x ∈ E := by
  simp [regions,Mesh.block,h]

lemma Matching.clear_cells [DecidableEq ι] (m : Matching S X Y n) (h : Narrow n D u) (E : Row) :
    ∃ A ⊆ S, #(S \ A) ≤ #E*u ∧ ∀ i ∈ A, level D (X i) ∉ E ∧ level D (Y i) ∉ E := by
  let T := touch S X Y (regions n D E)
  refine ⟨S \ T,sdiff_subset,?_,?_⟩
  · have s : S \ (S \ T) ⊆ T := by intro i hi;simp only [mem_sdiff] at hi;tauto
    exact (card_le_card s).trans ((m.touch_count _).trans
      (card_biUnion_le_card_mul _ _ _ (fun i _ => h.cell i)))
  intro i hi
  obtain ⟨p,t⟩ := mem_sdiff.mp hi
  exact ⟨fun z => t (mem_filter.mpr ⟨p,.inl ((region_mem (m.fit i p).1).mpr z)⟩),
    fun z => t (mem_filter.mpr ⟨p,.inr ((region_mem (m.fit i p).2).mpr z)⟩)⟩
end CycleLengths.Shorten
