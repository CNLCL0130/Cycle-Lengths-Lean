import CycleLengths.CompleteRows
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n k h i j t a l g : ℕ} {M Y : Row} {F I B : Finset Row} {A : Finset Tile}
  {J K : Tile → Row} {D : List ℕ} {E : LinksSet}

def sameUnit (I : Finset Row) (A : Finset Tile) (J K : Tile → Row) (x y : ℕ) :=
  (∃ X ∈ I, x ∈ X ∧ y ∈ X) ∨ (∃ i ∈ A, x ∈ J i ∪ K i ∧ y ∈ J i ∪ K i)

def localChord (D : List ℕ) (I : Finset Row) (A : Finset Tile) (J K : Tile → Row)
    (e : ℕ × ℕ) :=
  ∃ x<D.length, ∃ y<D.length, (x+1<y ∨ y+1<x) ∧ sameUnit I A J K x y ∧
    e=edge (entry D x) (entry D y)

lemma Drawn.restrict (v : Drawn D E Y h I A J K) (d : 0<D.length) :
    ∃ R ⊆ E, (∀ e ∈ R, localChord D I A J K e) ∧ Drawn D R Y h I A J K := by
  classical
  let R := E.filter (localChord D I A J K)
  have keep {X : Row} (p : X ⊆ range (D.length-1+1))
      (u : ∀ x ∈ X, ∀ y ∈ X, sameUnit I A J K x y)
      {x y} (i : x ∈ X) (j : y ∈ X) (o : Original D E x y) : Original D R x y := by
    have a := mem_range.mp (p i)
    have b := mem_range.mp (p j)
    exact ⟨o.1,mem_filter.mpr ⟨o.2,x,by omega,y,by omega,o.1,u _ i _ j,rfl⟩⟩
  refine ⟨R,filter_subset _ _,fun _ m => (mem_filter.mp m).2,v.nested,v.pair,v.single,
    v.unique,v.separate,v.cover,?_,?_⟩
  · intro X m x i z
    obtain ⟨y,j,o⟩ := v.supplied.1 _ m _ i z
    exact ⟨y,j,keep (v.single _ m).1.fit (fun _ a _ b => .inl ⟨_,m,a,b⟩) i j o⟩
  intro i m
  obtain ⟨s,x,a,y,b,o⟩ := v.supplied.2 _ m
  have r := union_subset (v.pair _ m).1.fit (v.pair _ m).2.1.fit
  have u : ∀ x ∈ J i ∪ K i, ∀ y ∈ J i ∪ K i, sameUnit I A J K x y :=
    fun _ h₁ _ h₂ => .inr ⟨_,m,h₁,h₂⟩
  refine ⟨?_,x,a,y,b,keep r u (mem_union_left _ a) (mem_union_right _ b) o⟩
  intro z j w
  obtain ⟨q,e,f⟩ := s _ j w
  exact ⟨q,e,keep r u j e f⟩

def Partitioned (D : List ℕ) (E : LinksSet) (Y : Row) (h t a : ℕ) :=
  ∃ R ⊆ E, ∃ (I : Finset Row) (A : Finset Tile) (J K : Tile → Row),
    Drawn D R Y h I A J K ∧ (∀ e ∈ R, localChord D I A J K e) ∧
    (intervals I A J K).biUnion id = range D.length ∧
    Segment.suitable 24000 t a (D.length-1) h #I #A #(A.image Prod.fst)

end CycleLengths.Arrangement
