import CycleLengths.FullPartition
import CycleLengths.Regularize
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n k h i j t a l g : ℕ} {M Y : Row} {F I B : Finset Row} {A : Finset Tile}
  {J K : Tile → Row} {D : List ℕ} {E : LinksSet}

universe u
variable {d r : ℕ} {T W : Row} {f : ℕ → ℕ}

/-- The quantitative version for the packing step. Positions outside the
counted pieces are added as single intervals, retaining all group indices. -/
lemma RegularData.full (v : RegularData.{u} n k r T f M D W Y E g) (s : SizeControl d n k r g)
    (p : 0<d) :
    ∃ R ⊆ arrowsE T f, ∃ (I : Finset Row) (A : Finset Tile) (J K : Tile → Row),
      Drawn D R (placed D Y) (2*capacity n k r) I A J K ∧
      (∀ e ∈ R, localChord D I A J K e) ∧
      (intervals I A J K).biUnion id = range D.length ∧ #I+2*#A ≤ 255*k ∧
      #(A.image Prod.fst) ≤ g ∧ 2*capacity n k r ≤ unitWidth (3*(n+1)) (k/2) := by
  obtain ⟨A,I,J,K,si,sa,sg,_,w⟩ := v.trace
  let h := 2*capacity n k r
  let m := min h D.length
  have kp := p.trans_le s.large
  have dp : 0<D.length := v.route.strip.long
  have hp : 0<h := by
    have := s.lower
    by_contra! a
    have z : capacity n k r=0 := by unfold h at a;omega
    rw [z,mul_zero] at this;omega
  have mp : 0<m := lt_min hp dp
  have le : m ≤ h := min_le_left _ _
  have high : D.length ≤ k*m := by
    have u := v.route.size
    unfold m
    rcases le_total h D.length with e|e
    · rw [min_eq_left e]
      have := s.lower
      unfold h;rw [Nat.mul_left_comm];omega
    rw [min_eq_right e]
    exact Nat.le_mul_of_pos_left _ kp
  obtain ⟨B,b⟩ := fill_blanks w.pieces mp ((min_le_right _ _).trans (by omega))
  have est : #B ≤ 5*k+4*#(intervals I A J K) := by
    apply Nat.le_of_mul_le_mul_right _ mp
    have a := b.small
    rw [Nat.add_mul, Nat.mul_assoc 5]
    omega
  have c : #(intervals I A J K) ≤ #I+2*#A := by
    unfold intervals
    exact (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl card_image_le)) card_image_le).trans (by omega))
  have bd {X : Row} (e : X ⊆ range (D.length-1+1)) : #X ≤ D.length := by
    have z := card_le_card e
    rw [card_range] at z;omega
  have w' : Drawn D (arrowsE T f) (placed D Y) m I A J K := by
    refine ⟨w.nested,?_,?_,w.unique,w.separate,w.cover,w.supplied⟩
    · intro i hi
      obtain ⟨x,y,o,l⟩ := w.pair _ hi
      have dis : Disjoint (J i) (K i) :=
        disjoint_left.mpr (fun r a b => (lt_irrefl r) (o _ a _ b))
      refine ⟨x,y,o,le_min l ?_⟩
      rw [← card_union_of_disjoint dis]
      exact bd (union_subset x.fit y.fit)
    intro X hx
    obtain ⟨t,l⟩ := w.single _ hx
    exact ⟨t,le_min l (bd t.fit)⟩
  have y := w'.fill b
  have u : Drawn D (arrowsE T f) (placed D Y) h (I ∪ B) A J K :=
    ⟨y.nested,w.pair,fun _ i => ⟨(y.single _ i).1,(y.single _ i).2.trans le⟩,
      y.unique,y.separate,y.cover,y.supplied⟩
  obtain ⟨R,sr,loc,x⟩ := u.restrict dp
  refine ⟨R,sr,I ∪ B,A,J,K,x,loc,?_,?_,sg,s.scale.2.2.2⟩
  · rw [← Nat.sub_add_cancel dp]
    apply Subset.antisymm
    · intro i hi
      obtain ⟨X,m,z⟩ := mem_biUnion.mp hi
      exact (u.pieces _ m).fit z
    have eq : intervals (I ∪ B) A J K = intervals I A J K ∪ B := by
      unfold intervals; ac_rfl
    rw [eq]
    exact b.cover
  have := card_union_le I B
  omega
end CycleLengths.Arrangement
