import CycleLengths.GraphCover
namespace CycleLengths
open Finset SimpleGraph

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma all_ones (w : ι → ℕ) (A : Finset ι) (u : ∀ i ∈ A, w i = 1) :
    (∑ i ∈ A, w i) = #A := by
  rw [sum_congr (s₂ := A) (g := fun _ => 1) rfl u,sum_const]
  simp

theorem complete_weights (w : ι → ℕ) (A : Finset ι)
    (h : ∀ i ∈ A, w i ≤ #(units w A) + 1) :
    ∀ t ≤ ∑ i ∈ A, w i, ∃ T ⊆ A, (∑ i ∈ T, w i) = t := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases u : ∀ i ∈ A, w i = 1
    · rw [all_ones w A u]
      intro t ht
      obtain ⟨T,s,e⟩ := exists_subset_card_eq ht
      exact ⟨T,s,(all_ones w T (fun i hi => u i (s hi))).trans e⟩
    push_neg at u
    obtain ⟨a,ha,e⟩ := u
    have uu : units w (A.erase a) = units w A := by
      ext i
      simp only [units,mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by intro ne; exact e (ne ▸ h.2),h.1⟩,h.2⟩⟩
    have rec' := ih _ (erase_ssubset ha) (fun i hi => by rw [uu]; exact h i (mem_erase.mp hi).2)
    have us : units w A ⊆ A.erase a := by rw [← uu]; exact filter_subset _ _
    have hu : #(units w A) ≤ ∑ i ∈ A.erase a, w i := by
      have hv := all_ones w (units w A) fun _ hi => (mem_filter.mp hi).2
      exact hv.ge.trans (sum_le_sum_of_subset us)
    intro t ht
    by_cases b : t ≤ ∑ i ∈ A.erase a, w i
    · obtain ⟨T,s,g⟩ := rec' t b
      exact ⟨T,Subset.trans s (erase_subset _ _),g⟩
    have hh := sum_erase_add A w ha
    have := h a ha
    obtain ⟨T,s,g⟩ := rec' (t-w a) (by omega)
    have na : a ∉ T := fun h' => (mem_erase.mp (s h')).1 rfl
    exact ⟨insert a T,insert_subset ha (Subset.trans s (erase_subset _ _)),by rw [sum_insert na,g];omega⟩

abbrev Arc := ℕ × ℕ
abbrev src : Arc → ℕ := Prod.fst
abbrev wt : Arc → ℕ := Prod.snd
abbrev W (A : Finset Arc) := ∑ i ∈ A, wt i
abbrev Ed (n : ℕ) := cEdge n src wt
abbrev Packing (n : ℕ) := CPacks n src wt

variable {n m : ℕ} {A B : Finset Arc}

lemma edge_count (hs : ∀ i ∈ A, src i < n) (hw : ∀ i ∈ A, 2*wt i+1 ≤ n)
    (pa : Packing n A) :
    #(A.biUnion (Ed n)) = 2 * W A + #A := by
  have hh (i) (hi : i ∈ A) : #(Ed n i) = 2 * wt i + 1 := by
    unfold Ed cEdge
    rw [card_image_of_injOn,card_range]
    intro x hx y hy
    exact rot_inj (hs i hi) (lt_of_lt_of_le (mem_range.mp hx) (hw i hi))
      (lt_of_lt_of_le (mem_range.mp hy) (hw i hi))
  have dis : (A : Set Arc).PairwiseDisjoint (Ed n) := fun i hi j hj => pa i hi j hj
  rw [card_biUnion dis,sum_congr rfl hh,sum_add_distrib,← mul_sum]
  simp [W]

lemma edge_bound (hs : ∀ i ∈ A, src i < n) (hw : ∀ i ∈ A, 2*wt i+1 ≤ n)
    (pa : Packing n A) : 2 * W A + #A ≤ n := by
  rw [← edge_count hs hw pa]
  apply le_trans _ (card_range n).le
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt (hs i hi)))

def ladder (n m : ℕ) := (range (m+1)).image fun i => n-2*i
lemma ladder_card (h : 2*m ≤ n) : #(ladder n m) = m+1 := by
  rw [ladder,card_image_of_injOn,card_range]
  intro i hi j hj e
  have := mem_range.mp hi
  have := mem_range.mp hj
  dsimp at e
  omega

lemma ladder_range {t : ℕ} (h : t ∈ ladder n m) : n-2*m ≤ t ∧ t ≤ n := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  rw [mem_range] at hi
  omega

lemma ladder_extra {T : Finset ℕ} {x : ℕ} (h : 2*m ≤ n)
    (lo : ladder n m ⊆ T) (up : #T ≤ m+1+x) {D : Finset ℕ} (s : D ⊆ T)
    (d : Disjoint D (ladder n m)) : #D ≤ x := by
  have e := card_le_card (union_subset s lo)
  rw [card_union_of_disjoint d,ladder_card h] at e
  omega

variable {V : Type*} {G : SimpleGraph V}
namespace RingOrder
variable (C : RingOrder G n)
def Valid (i : Arc) : Prop := src i < n ∧ 0 < wt i ∧ 5 * (2*wt i+1) ≤ n ∧
    C.Chord (src i) (2*wt i+1)

lemma weight_room (hn : 15 ≤ n) (v : ∀ i ∈ A, C.Valid i) (pa : Packing n A) :
    2 * W A + 3 ≤ n := by
  have t := edge_bound (A := A) (n := n) (fun i hi => (v i hi).1)
    (fun i hi => by have := (v i hi).2.2.1;omega) pa
  by_cases h : 3 ≤ #A
  · omega
  have hw := sum_le_sum (s := A) (f := fun i => 10*wt i) (g := fun _ => n)
    (fun i hi => by dsimp;have := (v i hi).2.2.1;omega)
  rw [← mul_sum,sum_const,smul_eq_mul] at hw
  have := Nat.mul_le_mul_right n (by omega : #A ≤ 2)
  unfold W
  omega

lemma ladder_subset [Fintype V] (hn : 15 ≤ n) (v : ∀ i ∈ A, C.Valid i) (pa : Packing n A)
    (small : ∀ i ∈ A, wt i ≤ #(units wt A)+1) : ladder n (W A) ⊆ spectrum G := by
  have bound := C.weight_room hn v pa
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  change j ∈ range (W A+1) at hj
  rw [mem_range] at hj
  obtain ⟨T,st,eq⟩ := complete_weights wt A small j (by change j ≤ W A;omega)
  rw [mem_spectrum,← eq]
  exact C.shortcuts (fun i hi => (v i (st hi)).1)
    (fun i hi => by have := (v i (st hi)).2.2.1;omega) (fun i hi => (v i (st hi)).2.2.2)
    (pa.restrict st) (by rw [eq];omega)

end RingOrder
end CycleLengths
