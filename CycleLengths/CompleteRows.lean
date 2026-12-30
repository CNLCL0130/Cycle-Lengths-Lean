import CycleLengths.BlankRows
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n k h i j t a l g : ℕ} {M Y : Row} {F I B : Finset Row} {A : Finset Tile}
  {J K : Tile → Row} {D : List ℕ} {E : LinksSet}

def intervals (I : Finset Row) (A : Finset Tile) (J K : Tile → Row) :=
  I ∪ A.image J ∪ A.image K

lemma mem_intervals {X : Row} : X ∈ intervals I A J K ↔
    X ∈ I ∨ ∃ i ∈ A, X=J i ∨ X=K i := by
  simp only [intervals, mem_union,mem_image]
  constructor
  · rintro ((x|⟨i,m,rfl⟩)|⟨i,m,rfl⟩)
    · exact .inl x
    · exact .inr ⟨_,m,.inl rfl⟩
    exact .inr ⟨_,m,.inr rfl⟩
  rintro (x|⟨i,m,rfl|rfl⟩)
  · exact .inl (.inl x)
  · exact .inl (.inr ⟨_,m,rfl⟩)
  exact .inr ⟨_,m,rfl⟩

lemma Drawn.pieces (v : Drawn D E Y h I A J K) :
    ∀ X ∈ intervals I A J K, Piece (D.length-1) X := by
  intro X z
  rcases mem_intervals.mp z with u|⟨i,m,rfl|rfl⟩
  · exact (v.single _ u).1
  · exact (v.pair _ m).1
  exact (v.pair _ m).2.1

lemma Drawn.fill (v : Drawn D E Y h I A J K)
    (b : Blanks (D.length-1) h (intervals I A J K) B) :
    Drawn D E Y h (I ∪ B) A J K := by
  have j (i) (hi : i ∈ A) : J i ∈ intervals I A J K :=
    mem_intervals.mpr (.inr ⟨_,hi,.inl rfl⟩)
  have k (i) (hi : i ∈ A) : K i ∈ intervals I A J K :=
    mem_intervals.mpr (.inr ⟨_,hi,.inr rfl⟩)
  have u (x) (m : x ∈ I) : x ∈ intervals I A J K := mem_intervals.mpr (.inl m)
  refine ⟨v.nested,v.pair,fun _ m => (mem_union.mp m).elim (v.single _) (b.part _),?_,?_,?_,
    ?_,v.supplied.2⟩
  · intro X x Z z ne
    rcases mem_union.mp x with x|x <;> rcases mem_union.mp z with z|z
    · exact v.unique _ x _ z ne
    · exact (b.clear _ z _ (u _ x)).symm
    · exact b.clear _ x _ (u _ z)
    exact b.apart _ x _ z ne
  · intro i hi X x
    rcases mem_union.mp x with m|m
    · exact v.separate _ hi _ m
    exact ⟨b.clear _ m _ (j _ hi),b.clear _ m _ (k _ hi)⟩
  · intro i hi
    rcases v.cover i hi with ⟨X,x,m⟩|z
    · exact .inl ⟨_,mem_union_left _ x,m⟩
    exact .inr z
  intro X x
  rcases mem_union.mp x with m|m
  · exact v.supplied.1 _ m
  intro i hi y
  exfalso
  rcases v.cover _ y with ⟨Z,z,e⟩|⟨a,r,e⟩
  · exact disjoint_left.mp (b.clear _ m _ (u _ z)) hi e
  rcases mem_union.mp e with e|e
  · exact disjoint_left.mp (b.clear _ m _ (j _ r)) hi e
  exact disjoint_left.mp (b.clear _ m _ (k _ r)) hi e

lemma Drawn.complete (v : Drawn D E Y h I A J K) (p : 0<t)
    (s : Segment.suitable 2400 t a (D.length-1) h #I #A #(A.image Prod.fst)) (d : 0<D.length) :
    ∃ B, Drawn D E Y h (I ∪ B) A J K ∧
      (intervals (I ∪ B) A J K).biUnion id = range D.length ∧
      Segment.suitable 24000 t a (D.length-1) h #(I ∪ B) #A #(A.image Prod.fst) := by
  obtain ⟨sa,st,sz,sg⟩ := s
  have hp : 0<h := p.trans_le st
  have small := (Nat.le_mul_of_pos_left h (Nat.succ_pos #(A.image Prod.fst))).trans
    ((Nat.le_mul_of_pos_left _ p).trans sg)
  obtain ⟨B,b⟩ := fill_blanks v.pieces hp small
  refine ⟨B,v.fill b,?_,sa,st,?_,sg⟩
  · rw [← Nat.sub_add_cancel d]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨X,m,z⟩ := mem_biUnion.mp hx
      exact ((v.fill b).pieces _ m).fit z
    have eq : intervals (I ∪ B) A J K = intervals I A J K ∪ B := by
      unfold intervals; ac_rfl
    rw [eq]
    exact b.cover
  have c : #(intervals I A J K) ≤ #I+2*#A := by
    unfold intervals
    exact (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl card_image_le)) card_image_le).trans (by omega))
  have e := Nat.mul_le_mul_right h (show #(intervals I A J K) ≤ 2*(#I+#A) by omega)
  rw [Nat.mul_assoc] at e
  have m := b.small
  rw [Nat.mul_assoc] at m
  have z := Nat.mul_le_mul_right h (show #(I ∪ B)+#A ≤ (#I+#A)+#B by
    have := card_union_le I B;omega)
  rw [Nat.add_mul (#I+#A)] at z
  omega
end CycleLengths.Arrangement
