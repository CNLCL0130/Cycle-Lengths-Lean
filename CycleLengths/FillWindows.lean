import CycleLengths.PairGaps
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}
variable {i j : Tile} {k u z : ℕ} {W B S N : Row} {I : Finset Row} {J K : Tile → Row}

theorem fill_windows (ar : Arrows (n+1) T f) (cap : ∀ x, #(heads T f {x}) ≤ r)
    (p : 0<k) (s : B ⊆ T) (short : ∀ x ∈ B, highEnd T f x-lowEnd T f x ≤ u)
    (mask : Guard N W) (cuts : ∀ i ∈ A, Guard N (patch L R i)) :
    ∃ S I, WindowsFor n (unitWidth (2*(n+1)) k) T f B W A L R S I ∧
      #I ≤ k+2*#N+1 ∧ #(B \ S) ≤ Shorten.width T f W+(k+2*#N)*(2*(u+r)+1) ∧
      ∀ X ∈ I, Disjoint X N := by
  classical
  let F := grid n k T f N
  let E := touch T (location T f) (onHead T f) (strips F (u+r))
  let S := B \ (hits T f W ∪ E)
  let b := slot n T f F
  let I := (S.image b).filter fun X => Disjoint X (carpet A L R)
  have sub : S ⊆ B := sdiff_subset
  have meet (x) (hx : x ∈ S) :
      x ∈ b x ∧ f x ∈ b x ∧ Disjoint (b x) N := by
    have v := s (sub hx)
    apply short_slot ar cap v (short x (sub hx))
    exact fun l => (mem_sdiff.mp hx).2 (mem_union_right _ (mem_filter.mpr ⟨v,.inl l⟩))
  have fresh (x) (hx : x ∈ S) : x ∉ W :=
    fun e => (mem_sdiff.mp hx).2 (mem_union_left _ (hits_iff.mpr ⟨s (sub hx),.inl e⟩))
  have solid (x) : Solid (b x) := region_solid _ _ _ _ (level_mono _)
  have same (x) (hx : x ∈ S) (y) (hy : y ∈ S) (m : x ∈ b y) : b x=b y := by
    by_contra e
    exact disjoint_left.mp (slot_dis e) (meet x hx).1 m
  have within (i) (hi : i ∈ A) (x) (hx : x ∈ S) (y) (hy : y ∈ b x)
      (z : y ∈ patch L R i) : b x ⊆ patch L R i := by
    intro j hj
    by_contra h
    exact disjoint_left.mp (cuts i hi _ (solid x) (meet _ hx).2.2 j hj h) hy z
  refine ⟨S,I,⟨sub,?_,?_,?_,?_,?_,Subset.trans sub s⟩,?_,?_,?_⟩
  · intro X hX
    obtain ⟨a,d⟩ := mem_filter.mp hX
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨l,_,m⟩ := meet _ hx
    have fit : b x ⊆ range (n+1) := fun _ h => mem_range.mpr (mem_region.mp h).1
    exact ⟨⟨⟨x,l⟩,solid _,fit⟩,slot_size ar (grid_narrow p T f N n) _,
      mask _ (solid x) m x l (fresh _ hx),d⟩
  · intro X hX Y hY e
    obtain ⟨_,_,rfl⟩ := mem_image.mp (mem_filter.mp hX).1
    obtain ⟨_,_,rfl⟩ := mem_image.mp (mem_filter.mp hY).1
    exact slot_dis e
  · intro X hX x m hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hX).1
    rw [← same x hx y hy m]
    exact (meet x hx).2.1
  · intro i hi x m hx
    exact within i hi x hx x (meet _ hx).1 m (meet _ hx).2.1
  · intro x hx
    have u := (meet _ hx).1
    by_cases d : Disjoint (b x) (carpet A L R)
    · exact .inr ⟨b x,mem_filter.mpr ⟨mem_image_of_mem _ hx,d⟩,u⟩
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp d
    obtain ⟨i,hi,l⟩ := mem_biUnion.mp hy'
    exact .inl (mem_biUnion.mpr ⟨i,hi,within i hi x hx y hy l u⟩)
  · exact (card_filter_le _ _).trans ((slot_count _ _ _ _ _).trans (Nat.succ_le_succ (grid_size _ _ _ _ _)))
  · exact (remove_cost _ _).trans ((card_union_le _ _).trans (Nat.add_le_add (hits_width _ _ _)
      ((ar.matching.trim F _).trans (Nat.mul_le_mul_right _ (grid_size _ _ _ _ _)))))
  intro X hX
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hX).1
  exact (meet _ hx).2.2
end CycleLengths.Arrangement
