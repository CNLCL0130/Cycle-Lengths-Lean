import CycleLengths.GapGrid
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}
variable {i j : Tile} {k u z : ℕ} {W B S N : Row} {I : Finset Row} {J K : Tile → Row}

def patch (L R : Tile → Row) (i : Tile) := L i ∪ R i
def carpet (A : Finset Tile) (L R : Tile → Row) := A.biUnion (patch L R)

lemma Raw.pair_dis (v : Raw n w T f M Z C L R U V O)
    (a : i ∈ Z.image C) (b : j ∈ Z.image C) (ne : i ≠ j) :
    Disjoint (patch L R i) (patch L R j) := by
  have group {x} (h : x ∈ Z.image C) :
      x.1 ∈ Z.image (fun i => (C i).1) := by
    obtain ⟨_,k,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ k
  obtain ⟨_,_,l,r,_⟩ := v.pairs i a
  obtain ⟨_,_,x,y,_⟩ := v.pairs j b
  by_cases e : i.1=j.1
  · rw [← e] at x y
    have d := (v.sides.pieces _ (group a)).2.2.2.2.dis
    have side {o : Bool} {A B : Row} (z : sideOrder o A B) : Disjoint A B := by
      unfold sideOrder at z
      split at z
      · exact z.dis
      exact z.dis.symm
    have z : Disjoint (L i) (L j) ∧ Disjoint (R i) (R j) := by
      rcases v.straight _ a _ b e ne with ⟨t,p⟩|⟨t,p⟩
      · exact ⟨t.dis,side p⟩
      exact ⟨t.dis.symm,(side p).symm⟩
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨z.1,d.mono l y⟩,
      disjoint_union_right.mpr ⟨d.symm.mono r x,z.2⟩⟩
  obtain ⟨d,h,m,n⟩ := v.sides.separate _ (group a) _ (group b) e
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨d.dis.mono l x,h.dis.mono l y⟩,
    disjoint_union_right.mpr ⟨m.dis.mono r x,n.dis.mono r y⟩⟩

lemma Raw.locate (v : Raw n w T f M Z C L R U V O) {x : ℕ} (a : x ∈ Z) :
    x ∈ patch L R (C x) ∧ f x ∈ patch L R (C x) := by
  obtain ⟨l,r⟩ := v.occupied _ a
  have e : edge (lowSite T f x) (highSite T f x)=arrow f x := site_edge T f (x,false)
  rcases edge_eq.mp e with ⟨p,q⟩|⟨p,q⟩ <;> rw [p] at l <;> rw [q] at r
  · exact ⟨mem_union_left _ l,mem_union_right _ r⟩
  exact ⟨mem_union_right _ r,mem_union_left _ l⟩

lemma Raw.patch_guard (v : Raw n w T f M Z C L R U V O) (s : A ⊆ Z.image C) :
    ∃ N : Row, #N ≤ 4*#A ∧ ∀ i ∈ A, Guard N (patch L R i) := by
  have aux (i) (hi : i ∈ A) : ∃ D : Row, #D ≤ 4 ∧ Guard D (patch L R i) := by
    obtain ⟨x,y,_⟩ := v.pairs i (s hi)
    obtain ⟨a,_,l,u⟩ := x.solid.guard
    obtain ⟨b,_,r,t⟩ := y.solid.guard
    exact ⟨_,(card_union_le _ _).trans (by omega),u.union t⟩
  choose! m h g using aux
  exact ⟨A.biUnion m,by rw [Nat.mul_comm];exact card_biUnion_le_card_mul _ _ _ h,
    fun i hi => (g i hi).mark (fun _ x => mem_biUnion.mpr ⟨i,hi,x⟩)⟩

def longKept (Z : Row) (C : ℕ → Tile) (A : Finset Tile) := Z.filter fun x => C x ∈ A

def internal (f : ℕ → ℕ) (K X : Row) := ∀ x ∈ X, x ∈ K → f x ∈ X

structure WindowsFor (n w : ℕ) (T : Row) (f : ℕ → ℕ) (B W : Row) (A : Finset Tile)
    (L R : Tile → Row) (S : Row) (I : Finset Row) : Prop where
  sub : S ⊆ B
  part : ∀ X ∈ I, Piece n X ∧ #X ≤ w ∧ Disjoint X W ∧ Disjoint X (carpet A L R)
  separate : ∀ X ∈ I, ∀ Y ∈ I, X ≠ Y → Disjoint X Y
  closed : ∀ X ∈ I, internal f S X
  within : ∀ i ∈ A, internal f S (patch L R i)
  cover : ∀ x ∈ S, x ∈ carpet A L R ∨ ∃ X ∈ I, x ∈ X
  tails : S ⊆ T

lemma WindowsFor.account (v : Raw n w T f M Z C L R U V O) (s : A ⊆ Z.image C)
    (y : WindowsFor n u T f B W A L R S I) :
    let Y := longKept Z C A ∪ S
    (∀ x ∈ Y, x ∈ carpet A L R ∨ ∃ X ∈ I, x ∈ X) ∧
    (∀ i ∈ A, internal f Y (patch L R i)) ∧ (∀ X ∈ I, internal f Y X) ∧ Y ⊆ T := by
  have h (x) (hx : x ∈ longKept Z C A) : x ∈ carpet A L R :=
    mem_biUnion.mpr ⟨_,(mem_filter.mp hx).2,(v.locate (mem_filter.mp hx).1).1⟩
  refine ⟨fun x hx => (mem_union.mp hx).elim (fun e => .inl (h x e)) (y.cover _),?_,?_,
    union_subset (Subset.trans (filter_subset _ _) v.sub) y.tails⟩
  · intro i hi x xm hx
    rcases mem_union.mp hx with e|e
    · obtain ⟨k,l⟩ := mem_filter.mp e
      have a := v.locate k
      have eq : i=C x := by
        by_contra ne
        exact disjoint_left.mp (v.pair_dis (s hi) (s l) ne) xm a.1
      rw [eq];exact a.2
    exact y.within _ hi _ xm e
  intro X hX x xm hx
  exact (mem_union.mp hx).elim (fun e => (disjoint_left.mp (y.part X hX).2.2.2 xm (h _ e)).elim)
    (y.closed X hX x xm)
end CycleLengths.Arrangement
