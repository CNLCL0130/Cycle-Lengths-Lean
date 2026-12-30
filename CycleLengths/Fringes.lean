import CycleLengths.Quartets
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}

structure OutPair (S : Row) (σ : ℕ → ℕ) (b x y : ℕ) : Prop where
  left : x ∈ S
  right : y ∈ S
  sep : x+b ≤ y
  far : b ≤ apart (σ x) (σ y)

lemma far_ends (s : Board n H σ) (p : S ⊆ activeEnds H σ) (e : ∀ x ∈ S, σ x ∉ S)
    (h : 0<b) (v : 5*b ≤ #S) : ∃ x y, OutPair S σ b x y := by
  have m : Matching S id σ n := by
    refine ⟨fun _ i => ⟨s.fits (p i),s.fits (s.flip (p i))⟩,
      Function.injective_id.injOn,s.inv.injective.injOn,?_⟩
    intro x hx y hy d
    exact e y hy (d ▸ hx)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #S by omega)
  obtain ⟨j,hj,l,u⟩ := far_link (t:=b-1) m (by omega) i (σ i)
  simp only [id] at l
  rcases le_total i j with d|d
  · exact ⟨i,j,hi,hj,by omega,by unfold apart;omega⟩
  exact ⟨j,i,hj,hi,by omega,by unfold apart;omega⟩

lemma OutPair.enlarge (z : OutPair A σ b x y) (h : A ⊆ S) : OutPair S σ b x y :=
  ⟨h z.left,h z.right,z.sep,z.far⟩

def buffered (S : Row) (σ : ℕ → ℕ) (r b i : ℕ) :=
  (∃ x y, OutPair S σ b x y ∧ y+r < i) ∧
  (∃ x y, OutPair S σ b x y ∧ i+r<x)

theorem fringe (s : Board n H σ) (p : S ⊆ activeEnds H σ) (e : ∀ x ∈ S, σ x ∉ S)
    (h : r<b) : ∃ D ⊆ S, #D ≤ 12*b ∧ ∀ i ∈ S, i ∉ D → buffered S σ r b i := by
  by_cases small : #S ≤ 12*b
  · exact ⟨S,Subset.refl _,small,fun _ m t => (t m).elim⟩
  obtain ⟨A,l,B,u,x,y,j,k,_⟩ := Arrangement.end_sets
    (F:=S) (x:=id) (m:=6*b) Function.injective_id.injOn (by omega)
  have aux (E : Row) (a : E ⊆ S) (m : #E=6*b) (D : Row) (t : #D ≤ b) :
      ∃ i k, OutPair (E \ D) σ b i k := by
    have g : E \ D ⊆ S := Subset.trans sdiff_subset a
    have z := card_sdiff_add_card_inter E D
    have o : #(E ∩ D) ≤ #D := card_le_card inter_subset_right
    exact far_ends s (Subset.trans g p) (fun _ i w => e _ (g i) (g w)) (by omega) (by omega)
  refine ⟨_,union_subset l u,(card_union_le _ _).trans (by omega),?_⟩
  intro i hi d
  have v := mem_sdiff.mpr ⟨hi,d⟩
  constructor
  · obtain ⟨a,c,t⟩ := aux A l x (Icc (i-r) i) (by rw [Nat.card_Icc];omega)
    obtain ⟨w,o⟩ := mem_sdiff.mp t.right
    have q : c < i := j c w i v
    rw [mem_Icc] at o
    exact ⟨_,_,t.enlarge (Subset.trans sdiff_subset l),by omega⟩
  obtain ⟨a,c,t⟩ := aux B u y (Icc i (i+r)) (by rw [Nat.card_Icc];omega)
  obtain ⟨w,o⟩ := mem_sdiff.mp t.left
  have q : i<a := k i v a w
  rw [mem_Icc] at o
  exact ⟨_,_,t.enlarge (Subset.trans sdiff_subset u),by omega⟩

lemma Barrier.separate (s : Board n H σ) (o : Barrier H σ M F ε r m u)
    (sx : Patch M m X) (sy : Patch M m Y) (sz : Patch M m Z) (phase : follows r X Y Z)
    (uy : remote r X Y) (uz : remote r X Z)
    (fy : ∀ i ∈ A, castsTo H F σ X Y i) (fz : ∀ i ∈ B, castsTo H F σ X Z i)
    (pa : NegPairs H σ ε L b A) (pb : NegPairs H σ ε L b B)
    (small : 4*L*u < b) (gap : r<b) (ax : buffered A σ r b x) (by' : buffered B σ r b y) :
    y+r<x := by
  by_contra! le
  obtain ⟨a,c,l,t⟩ := ax.1
  obtain ⟨i,j,g,w⟩ := by'.2
  have h := pa a l.left c l.right l.sep l.far
  have k := pb i g.left j g.right g.sep g.far
  have m := o.reverse s sx sy uy (fy _ l.left) (fy _ l.right) small gap l.sep l.far h
  have n := o.reverse s sx sz uz (fz _ g.left) (fz _ g.right) small gap g.sep g.far k
  have := l.sep
  have := g.sep
  exact o.no_aabb s sx sy sz phase uy uz (fy _ l.left) (fy _ l.right) (fz _ g.left) (fz _ g.right)
    (by omega) (by omega) (by omega) (by omega) (by omega) small h k
end CycleLengths.Shorten
