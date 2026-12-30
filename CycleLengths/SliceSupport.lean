import CycleLengths.ParseLayout
namespace CycleLengths.Arrangement
open Finset SimpleGraph Mesh Segment
variable {V : Type*} {G : SimpleGraph V} {n h x y : ℕ} {P : Segment G n}
    {K W : Row} {X Y : Slice n} {d : Duo n} {p q : Bool}

def InnerEdge (P : Segment G n) (x y : ℕ) :=
  (x+1<y ∨ y+1<x) ∧ G.Adj (P.v x) (P.v y)

def Supports (P : Segment G n) (K W : Row) :=
  ∀ i ∈ W, i ∈ K → ∃ j ∈ W, InnerEdge P i j

def axis (P : Segment G n) (X : Slice n) (p : Bool) := Links.crop P X.order X.bound p
def localIndex (X : Slice n) (p : Bool) (x : ℕ) := Links.index X.lo X.hi p x

lemma coord_hit (P : Segment G n) (p : Bool) (u : x ∈ X.row) :
    localIndex X p x ≤ X.hi-X.lo ∧ (axis P X p).v (localIndex X p x)=P.v x := by
  obtain ⟨a,b⟩ := mem_Icc.mp u
  obtain ⟨g,v⟩ := Links.unindex p a b
  exact ⟨g,congrArg P.v v⟩

lemma coord_injective (X : Slice n) (p : Bool) (K : Row) :
    Set.InjOn (localIndex X p) ↑(X.row ∩ K) := by
  intro i hi j hj eq
  obtain ⟨a,b⟩ := mem_Icc.mp (mem_inter.mp hi).1
  obtain ⟨c,d⟩ := mem_Icc.mp (mem_inter.mp hj).1
  exact (Links.unindex p a b).2.symm.trans ((congrArg (Links.coord X.lo X.hi p) eq).trans
    (Links.unindex p c d).2)

lemma coord_vertex (p : Bool) (u : x ∈ X.row) (v : y ∈ X.row) (z : InnerEdge P x y) :
    localIndex X p x ∈ (axis P X p).vertices := by
  obtain ⟨a,b⟩ := coord_hit P p u
  obtain ⟨c,d⟩ := coord_hit P p v
  obtain ⟨s,t⟩ := z
  apply (axis P X p).vertex_iff.mpr
  refine ⟨a,_,c,?_,by rw [b,d];exact t⟩
  have := mem_Icc.mp u
  have := mem_Icc.mp v
  cases p <;> simp [localIndex,Links.index] <;> omega

lemma Supports.single (v : Supports P K X.row) : Slice.count K X ≤ covered (P.cutPath X).chords := by
  change #(X.row ∩ K) ≤ #(axis P X false).vertices
  apply card_le_card_of_injOn (localIndex X false) _ (coord_injective X false K)
  intro i hi
  obtain ⟨a,b⟩ := mem_inter.mp hi
  obtain ⟨j,e,g⟩ := v i a b
  exact coord_vertex _ a e g

lemma Supports.side (v : Supports P K (X.row ∪ Y.row)) (p q : Bool) :
    Slice.count K X ≤ #((axis P X p).vertices ∪ (axis P X p).heads (axis P Y q)) := by
  classical
  apply card_le_card_of_injOn (localIndex X p) _ (coord_injective X p K)
  intro i hi
  obtain ⟨a,b⟩ := mem_inter.mp hi
  obtain ⟨j,e,g⟩ := v i (mem_union_left _ a) b
  rcases mem_union.mp e with jx|jy
  · exact mem_union_left _ (coord_vertex p a jx g)
  obtain ⟨r,s⟩ := coord_hit P p a
  obtain ⟨u,t⟩ := coord_hit P q jy
  exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le r),_,u,
    by rw [s,t];exact g.2⟩)

lemma Supports.live (v : Supports P K (d.L.row ∪ d.R.row))
    (small : d.L.size+d.R.size ≤ h) (link : ∃ i ∈ d.L.row, ∃ j ∈ d.R.row, G.Adj (P.v i) (P.v j)) :
    P.Live d K h := by
  refine ⟨by unfold Duo.width;unfold Slice.size at small;omega,?_,?_⟩
  · obtain ⟨i,hi,j,hj,g⟩ := link
    obtain ⟨a,b⟩ := coord_hit P false hi
    obtain ⟨c,e⟩ := coord_hit P true hj
    exact ⟨_,_,a,c,b.symm ▸ e.symm ▸ g⟩
  have a := v.side false true
  rw [union_comm] at v
  exact Nat.add_le_add a (v.side true false)
end CycleLengths.Arrangement
