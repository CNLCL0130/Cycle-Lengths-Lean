import CycleLengths.ChainRoom
import CycleLengths.Linear
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh
variable {V : Type*} {G : SimpleGraph V} {n a b k : ℕ} {P : Segment G n}

structure Slice (n : ℕ) where
  lo : ℕ
  hi : ℕ
  order : lo ≤ hi
  bound : hi ≤ n
  deriving DecidableEq

def Slice.row (i : Slice n) := Icc i.lo i.hi
def Slice.size (i : Slice n) := i.hi-i.lo+1
def Slice.count (K : Row) (i : Slice n) := #(i.row ∩ K)
def cutPath (P : Segment G n) (i : Slice n) := Links.crop P i.order i.bound false

noncomputable def localSet (P : Segment G n) (i : Slice n) := (P.cutPath i).savings
noncomputable def localGcd (P : Segment G n) (i : Slice n) := (P.cutPath i).modulus
noncomputable def localNu (P : Segment G n) (i : Slice n) := nu (P.cutPath i).chords
noncomputable def weight (P : Segment G n) (K : Row) (i : Slice n) :=
  min (Slice.count K i) (Dense.top (P.localSet i))

lemma Slice.card (i : Slice n) : #i.row = i.size := by
  have := i.order
  rw [row,Nat.card_Icc,size]
  omega

lemma mem_local {i : Slice n} (h : k ∈ P.localSet i) :
    P.Saving i.lo i.hi k := by
  classical
  obtain ⟨_,t,eq,w,p,len,s⟩ := mem_filter.mp h
  have s' : ∀ x ∈ w.support, ∃ j ≤ n, (i.lo ≤ j ∧ j ≤ i.hi) ∧ P.v j=x := by
    intro x hx
    obtain ⟨j,hj,_,v⟩ := s x hx
    have g := Links.coord_bounds i.order false hj
    exact ⟨_,g.2.trans i.bound,g,v⟩
  have l := i.order
  have a : P.v i.lo=(P.cutPath i).v 0 := by simp [cutPath,Links.crop,Links.coord]
  have b : P.v i.hi=(P.cutPath i).v (i.hi-i.lo) := by
    simp [cutPath,Links.crop,Links.coord,Nat.add_sub_of_le l]
  refine ⟨t,by omega,?_⟩
  unfold Piece
  rw [a,b]
  exact ⟨w,p,len,s'⟩

lemma local_bound (P : Segment G n) (i : Slice n) :
    Dense.top (P.localSet i) ≤ i.hi-i.lo := by
  have h := mem_local (P:=P) (i:=i) (Dense.top_mem (P.cutPath i).zero)
  have := h.bound
  omega

lemma weight_bound (P : Segment G n) (K : Row) (i : Slice n) : P.weight K i ≤ i.hi-i.lo :=
  (min_le_right _ _).trans (local_bound _ _)

lemma Slice.room {K F : Row} (i : Slice n) (d : Disjoint K F) :
    Slice.count K i + #(i.row ∩ F) ≤ i.size := by
  rw [count,← card_union_of_disjoint (d.mono inter_subset_right inter_subset_right),← i.card]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

lemma local_coeff {K : Row} {i : Slice n} (pos : 0 < Slice.count K i)
    (covered' : Slice.count K i ≤ covered (P.cutPath i).chords) (small : P.localGcd i ≤ 2) :
    let v := P.weight K i + if P.localGcd i=1 then P.weight K i else 0
    2*Slice.count K i ≤ 6*v ∧ 2*Slice.count K i ≤ 5*v+2*P.localNu i := by
  obtain ⟨p,_,u,w,_⟩ := lemma3_4 (P.cutPath i) (pos.trans_le covered')
  change 0 < P.localGcd i at p
  change _ ≤ 6*(Dense.top (P.localSet i)/P.localGcd i) at u
  change _ ≤ 5*(Dense.top (P.localSet i)/P.localGcd i)+P.localNu i at w
  dsimp only [weight]
  split
  · rename_i h
    rw [h,Nat.div_one] at u w
    omega
  rw [show P.localGcd i=2 by omega] at u w
  omega

lemma shifted_edge (P : Segment G n) (i : Slice n) (x : Edge)
    (hx : x ∈ (P.cutPath i).chords) :
    (i.lo+left x,i.lo+right x) ∈ P.chords ∧ i.lo+right x ≤ i.hi := by
  obtain ⟨l,u,e⟩ := valid x hx
  have := i.order
  have := i.bound
  exact ⟨mem_chords.mpr ⟨by change i.lo+left x+1 < i.lo+right x;omega,by change i.lo+right x ≤ n;omega,e⟩,by omega⟩
end CycleLengths.Segment
