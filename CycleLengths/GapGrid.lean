import CycleLengths.TurnRows
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}

variable {i j k u z : ℕ} {W B S H₁ : Row}

def grid (n k : ℕ) (T : Row) (f : ℕ → ℕ) (M : Row) :=
  ticks (2*(n+1)) k ∪ M.image (location T f) ∪ M.image (fun x => location T f (x+1))

lemma grid_size (n k T f M) : #(grid n k T f M) ≤ k+2*#M := by
  unfold grid
  exact (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (ticks_bound _ _) card_image_le)) card_image_le).trans (by omega))

lemma grid_narrow (p : 0<k) (T f M n) :
    Narrow (2*(n+1)) (grid n k T f M) (unitWidth (2*(n+1)) k) := by
  intro x hx y hy e
  apply narrow p _ _ hx _ hy
  have sub : ticks (2*(n+1)) k ⊆ grid n k T f M :=
    Subset.trans subset_union_left subset_union_left
  have imp {u v} (h : level (ticks (2*(n+1)) k) u<level (ticks (2*(n+1)) k) v) :
      level (grid n k T f M) u<level (grid n k T f M) v := by
    obtain ⟨a,b,c⟩ := level_lt.mp h
    exact level_lt.mpr ⟨a,sub b,c⟩
  exact le_antisymm (le_of_not_gt (fun h => (imp h).ne e.symm))
    (le_of_not_gt (fun h => (imp h).ne e))

lemma far_same (h : i ∉ strips W u) (s : i ≤ j+u) (t : j ≤ i+u) :
    level W i=level W j := by
  rcases lt_trichotomy (level W i) (level W j) with l|l|l
  · obtain ⟨a,b,c,d⟩ := level_lt.mp l
    exact (h (mem_biUnion.mpr ⟨a,b,disk_mem.mpr (by omega)⟩)).elim
  · exact l
  obtain ⟨a,b,c,d⟩ := level_lt.mp l
  exact (h (mem_biUnion.mpr ⟨a,b,disk_mem.mpr (by omega)⟩)).elim

lemma grid_clear (h : location T f i ∉ strips (grid n k T f M) u)
    (e : level (grid n k T f M) (location T f j)=level (grid n k T f M) (location T f i)) :
    j ∉ M := by
  intro m
  have l : location T f j ∈ grid n k T f M :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ m))
  have r : location T f (j+1) ∈ grid n k T f M := mem_union_right _ (mem_image_of_mem _ m)
  rcases lt_trichotomy i j with a|a|a
  · exact (level_lt.mpr ⟨_,l,loc_mono T f a,le_rfl⟩).ne e.symm
  · subst i;exact h (mem_biUnion.mpr ⟨_,l,disk_mem.mpr (by omega)⟩)
  exact (level_lt.mpr ⟨_,r,loc_mono T f (Nat.lt_succ_self _),(loc_mono _ _).monotone a⟩).ne e

def slot (n : ℕ) (T : Row) (f : ℕ → ℕ) (W : Row) (i : ℕ) :=
  region (n+1) T f (level W) (level W (location T f i))

lemma slot_size (ar : Arrows (n+1) T f) (s : Narrow (2*(n+1)) W u) (i : ℕ) :
    #(slot n T f W i) ≤ u := by
  apply le_trans _ (s.cell (level W (location T f i)))
  apply card_le_card_of_injOn (location T f) _ (loc_mono T f).injective.injOn
  intro j h
  obtain ⟨x,e⟩ := mem_region.mp h
  exact mem_filter.mpr ⟨mem_range.mpr ((loc_mono _ _ x).trans_le ar.limit),e⟩

lemma slot_count (S : Row) (n T f W) : #(S.image (slot n T f W)) ≤ #W+1 := by
  have h : S.image (slot n T f W) ⊆
      (range (#W+1)).image (region (n+1) T f (level W)) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le (level_le _ _)))
  exact (card_le_card h).trans (card_image_le.trans (le_of_eq (card_range _)))

lemma slot_dis (e : slot n T f W i ≠ slot n T f W j) : Disjoint (slot n T f W i) (slot n T f W j) :=
  region_dis _ _ _ _ fun a => e (congrArg (region _ _ _ _) a)

lemma short_slot (ar : Arrows (n+1) T f) (cap : ∀ x, #(heads T f {x}) ≤ r)
    (s : i ∈ T) (h : highEnd T f i-lowEnd T f i ≤ u)
    (a : location T f i ∉ strips (grid n k T f M) (u+r)) :
    i ∈ slot n T f (grid n k T f M) i ∧ f i ∈ slot n T f (grid n k T f M) i ∧
    Disjoint (slot n T f (grid n k T f M) i) M := by
  have b := head_pos (f:=f) s
  rw [head_step] at b
  have := cap (f i)
  unfold highEnd lowEnd at h
  refine ⟨mem_region.mpr ⟨mem_range.mp (ar.sub s),rfl⟩,
    mem_region.mpr ⟨ar.fit i s,(far_same a (by omega) (by omega)).symm⟩,?_⟩
  exact disjoint_left.mpr fun _ p => grid_clear a (mem_region.mp p).2
end CycleLengths.Arrangement
