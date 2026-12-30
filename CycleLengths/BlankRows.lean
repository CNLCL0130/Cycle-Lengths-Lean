import CycleLengths.Change
import CycleLengths.GapGrid
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n k h i j t a l g : ℕ} {M Y : Row} {F I B : Finset Row} {A : Finset Tile}
  {J K : Tile → Row} {D : List ℕ} {E : LinksSet}

lemma slot_avoids (p : i ∉ M) (n k : ℕ) :
    Disjoint (slot n ∅ id (grid n k ∅ id M) i) M := by
  apply disjoint_left.mpr
  intro j hj m
  have e := (mem_region.mp hj).2
  have l : location ∅ id j ∈ grid n k ∅ id M :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ m))
  have r : location ∅ id (j+1) ∈ grid n k ∅ id M := mem_union_right _ (mem_image_of_mem _ m)
  rcases lt_trichotomy i j with z|z|z
  · exact (level_lt.mpr ⟨_,l,loc_mono ∅ id z,le_rfl⟩).ne e.symm
  · exact p (z.symm ▸ m)
  exact (level_lt.mpr ⟨_,r,loc_mono ∅ id (Nat.lt_succ_self _),(loc_mono _ _).monotone z⟩).ne e

structure Blanks (n h : ℕ) (F B : Finset Row) : Prop where
  cover : range (n+1) ⊆ (F ∪ B).biUnion id
  part : ∀ x ∈ B, Piece n x ∧ #x ≤ h
  apart : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Disjoint x y
  clear : ∀ x ∈ B, ∀ y ∈ F, Disjoint x y
  small : #B*h ≤ 5*(n+1)+4*#F*h

lemma fill_blanks (v : ∀ x ∈ F, Piece n x) (p : 0<h) (s : h ≤ n+1) :
    ∃ B, Blanks n h F B := by
  choose! U sub size mask using fun X z => (v X z).solid.guard
  let M := F.biUnion U
  let S := range (n+1) \ F.biUnion id
  let k := unitWidth (2*(n+1)) h
  let W := grid n k ∅ id M
  let b := slot n ∅ id W
  have inb (x) (m : x ∈ S) : x ∈ b x :=
    mem_region.mpr ⟨mem_range.mp (mem_sdiff.mp m).1,rfl⟩
  have solid (x) : Solid (b x) := region_solid _ _ _ _ (level_mono _)
  have none (x) (m : x ∈ S) (y) (q : y ∈ F) : x ∉ y :=
    fun w => (mem_sdiff.mp m).2 (mem_biUnion.mpr ⟨_,q,w⟩)
  have kp : 0<k := unit_pos _ _
  refine ⟨S.image b,?_,?_,?_,?_,?_⟩
  · intro x hx
    by_cases e : x ∈ F.biUnion id
    · obtain ⟨y,u,w⟩ := mem_biUnion.mp e
      exact mem_biUnion.mpr ⟨_,mem_union_left _ u,w⟩
    have m : x ∈ S := mem_sdiff.mpr ⟨hx,e⟩
    exact mem_biUnion.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ m),inb x m⟩
  · intro X z
    obtain ⟨x,m,rfl⟩ := mem_image.mp z
    have ar : Arrows (n+1) ∅ id := ⟨empty_subset _,by simp⟩
    refine ⟨⟨⟨_,inb x m⟩,solid _,fun _ i => mem_range.mpr (mem_region.mp i).1⟩,
      (slot_size ar (grid_narrow kp ∅ id M n) _).trans ?_⟩
    apply (Nat.div_lt_iff_lt_mul kp).mpr
    have : 2*(n+1) ≤ h*k := unit_large p
    omega
  · intro X x Y y ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp x
    obtain ⟨j,_,rfl⟩ := mem_image.mp y
    exact slot_dis ne
  · intro X z y q
    obtain ⟨x,m,rfl⟩ := mem_image.mp z
    have out : x ∉ M := by
      intro w
      obtain ⟨j,u,c⟩ := mem_biUnion.mp w
      exact none x m j u (sub _ u c)
    exact mask _ q _ (solid _) ((slot_avoids out n k).mono_right
      (fun _ i => mem_biUnion.mpr ⟨_,q,i⟩)) _ (inb x m) (none x m y q)
  have c : #M ≤ #F*2 := card_biUnion_le_card_mul _ _ _ size
  have d : #(S.image b) ≤ k+2*#M+1 :=
    (slot_count _ _ _ _ _).trans (Nat.add_le_add_right (grid_size _ _ _ _ _) _)
  have e : h*k ≤ 2*(2*(n+1)) := unit_small p (by omega)
  have m := Nat.mul_le_mul_right h (show #(S.image b) ≤ k+4*#F+1 by omega)
  rw [Nat.add_mul,Nat.add_mul,one_mul,mul_comm k] at m
  omega
end CycleLengths.Arrangement
