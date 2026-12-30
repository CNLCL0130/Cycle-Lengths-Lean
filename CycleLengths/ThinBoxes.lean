import CycleLengths.RectCut
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι κ : Type*} {S A : Finset ι} {X Y : ι → ℕ} {b r n t u v : ℕ} {C : ι → κ}
  {D : Row} {O : κ → Bool} {o : Bool}

def margins (S : Finset ι) (X Y : ι → ℕ) (D : Row) (r : ℕ) :=
  ∀ i ∈ S, X i ∉ strips D r ∧ Y i ∉ strips D r

lemma away {x : ℕ} (h : x ∉ strips D r) (m : t ∈ D) (l : x<t) : x+r<t := by
  by_contra! z
  exact h (mem_biUnion.mpr ⟨_,m,disk_mem.mpr (by omega)⟩)

lemma cuts_sum {E F : Row} (a : #E ≤ #D) (d : #F ≤ #D) : #(D ∪ E ∪ F) ≤ 3*#D := by
  have := card_union_le D E
  have := card_union_le (D ∪ E) F
  omega

theorem thin [DecidableEq κ] [DecidableEq ι] (m : Matching S X Y n)
    (x : SingleAt S C X D) (y : SingleAt S C Y D) (a : InBoxes S C X Y O b) (r : ℕ) :
    ∃ A ⊆ S, #(S \ A) ≤ 3*#D*(2*(b+r)+1) ∧ margins A X Y D (b+r) ∧
      Split A C X Y O D r ∧ Split A C Y X O D r := by
  obtain ⟨E,e,l⟩ := choose_cuts x a r
  obtain ⟨F,f,g⟩ := choose_cuts y (show InBoxes S C Y X O b from fun _ h => (a _ h).flip) r
  let T := D ∪ E ∪ F
  let A := S \ touch S X Y (strips T (b+r))
  have sub : A ⊆ S := sdiff_subset
  have clear (i) (hi : i ∈ A) (K : Row) (p : K ⊆ T) :
      X i ∉ strips K (b+r) ∧ Y i ∉ strips K (b+r) := by
    have h := (mem_sdiff.mp hi).2
    have u : strips K (b+r) ⊆ strips T (b+r) := by
      intro j hj
      obtain ⟨t,ht,z⟩ := mem_biUnion.mp hj
      exact mem_biUnion.mpr ⟨t,p ht,z⟩
    exact ⟨fun z => h (mem_filter.mpr ⟨sub hi,.inl (u z)⟩),
      fun z => h (mem_filter.mpr ⟨sub hi,.inr (u z)⟩)⟩
  have safe : margins A X Y D (b+r) :=
    fun i hi => clear i hi D (Subset.trans subset_union_left subset_union_left)
  refine ⟨A,sub,?_,safe,?_,?_⟩
  · have v : S \ A ⊆ touch S X Y (strips T (b+r)) := by
      intro i hi
      simp only [A,mem_sdiff] at hi;tauto
    exact (card_le_card v).trans ((m.trim T _).trans (Nat.mul_le_mul_right _ (cuts_sum e f)))
  · intro i hi j hj eq t ht lt le
    have q := away (safe i hi).1 ht lt
    exact l _ ht _ (sub hi) _ (sub hj) eq (by omega) le
      (clear j hj E (Subset.trans subset_union_right subset_union_left)).2
  intro i hi j hj eq t ht lt le
  have q := away (safe i hi).2 ht lt
  exact g _ ht _ (sub hi) _ (sub hj) eq (by omega) le (clear j hj F subset_union_right).1

def level (D : Row) (x : ℕ) := #(D.filter (· ≤ x))

lemma level_mono (D : Row) : Monotone (level D) := fun _ _ h => card_le_card
  (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans h⟩)

lemma level_lt : level D u<level D v ↔ ∃ t ∈ D, u<t ∧ t ≤ v := by
  constructor
  · intro h
    by_contra! w
    exact not_le.mpr h (card_le_card (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
      le_of_not_gt fun lt => not_lt.mpr (mem_filter.mp hi).2 (w i (mem_filter.mp hi).1 lt)⟩))
  rintro ⟨s,hs,g,l⟩
  apply card_lt_card
  refine ⟨fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,((mem_filter.mp hi).2.trans g.le).trans l⟩,?_⟩
  intro h
  exact not_le.mpr g (mem_filter.mp (h (mem_filter.mpr ⟨hs,l⟩))).2

lemma Split.compare {i j : ι} (h : Split S C X Y O D r) (hi : i ∈ S) (hj : j ∈ S)
    (e : C i=C j) (l : level D (X i)<level D (X j)) : lead (O (C i)) r (Y i) (Y j) := by
  obtain ⟨t,ht,u,v⟩ := level_lt.mp l
  exact h i hi j hj e t ht u v

lemma align_levels {i j : ι} (h : Split S C X Y O D r) (hi : i ∈ S) (hj : j ∈ S)
    (e : C i=C j) (l : level D (X i)<level D (X j)) :
    if O (C i) then level D (Y i) ≤ level D (Y j) else level D (Y j) ≤ level D (Y i) := by
  have z := h.compare hi hj e l
  unfold lead at z
  split <;> rename_i u
  · rw [if_pos u] at z;exact level_mono _ (by omega)
  rw [if_neg u] at z;exact level_mono _ (by omega)

lemma cross_gap {i j : ι} (h : margins S X Y D r) (hi : i ∈ S)
    (l : level D (X i)<level D (X j)) : X i+r<X j := by
  obtain ⟨t,ht,u,v⟩ := level_lt.mp l
  exact (away (h _ hi).1 ht u).trans_le v
end CycleLengths.Shorten
