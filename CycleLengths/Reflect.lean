import CycleLengths.Layout
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh
variable {V : Type*} {G : SimpleGraph V} {n h s t a b : ℕ} {P Q : Segment G n}
  {I : Finset (Slice n)} {K : Row}

def flip (P : Segment G n) : Segment G n where
  v i := P.v (n-i)
  inj := by
    intro i j l u eq
    have := P.inj _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) eq
    omega
  edge := by
    intro i hi
    have e := (P.edge (n-(i+1)) (by omega)).symm
    rwa [show n-(i+1)+1=n-i by omega] at e

def Opposite (P Q : Segment G n) := ∀ i ≤ n, Q.v i=P.v (n-i)
lemma opposite_flip (P : Segment G n) : P.Opposite P.flip := fun _ _ => rfl

lemma Opposite.symm (o : P.Opposite Q) : Q.Opposite P := by
  intro i hi
  rw [o _ (Nat.sub_le _ _),Nat.sub_sub_self hi]

lemma Opposite.save (o : P.Opposite Q) (u : P.Saving a b s) (bd : b ≤ n) :
    Q.Saving (n-b) (n-a) s := by
  obtain ⟨k,e,v⟩ := u
  obtain ⟨p,hp,l,w⟩ := v.reverse
  refine ⟨k,by omega,?_⟩
  unfold Piece
  rw [← o.symm _ bd,← o.symm _ (show a ≤ n by omega)]
  refine ⟨p,hp,l,?_⟩
  intro x hx
  obtain ⟨i,hi,lt,r⟩ := w x hx
  exact ⟨n-i,by omega,by omega,(o.symm _ hi).symm.trans r⟩

lemma Opposite.sub (o : P.Opposite Q) : P.savings ⊆ Q.savings := by
  classical
  intro x hx
  obtain ⟨_,k,e,p,hp,l,g⟩ := mem_filter.mp hx
  have z : P.Saving 0 n x := ⟨k,by omega,p,hp,l,by
    intro y hy
    obtain ⟨i,hi,_,v⟩ := g y hy
    exact ⟨i,hi,⟨Nat.zero_le _,hi⟩,v⟩⟩
  have f := o.save z le_rfl
  rw [Nat.sub_self,Nat.sub_zero] at f
  exact f.full

lemma Opposite.savings_eq (o : P.Opposite Q) : P.savings=Q.savings :=
  Subset.antisymm o.sub o.symm.sub

def Slice.mirror (i : Slice n) : Slice n :=
  ⟨n-i.hi,n-i.lo,Nat.sub_le_sub_left i.order _,Nat.sub_le _ _⟩

lemma Slice.twice (i : Slice n) : i.mirror.mirror=i := by
  have := i.order
  have := i.bound
  cases i
  simp only [mirror] at *
  congr <;> omega

lemma Slice.mirror_inj : Function.Injective (Slice.mirror (n:=n)) :=
  Function.LeftInverse.injective Slice.twice

lemma Slice.mirror_size (i : Slice n) : i.mirror.size=i.size := by
  have := i.order
  have := i.bound
  simp only [size,mirror];omega

def reflect (n : ℕ) (K : Row) := K.image (fun i => n-i)

lemma reflect_card (sub : K ⊆ range (n+1)) : #(reflect n K)=#K := by
  apply card_image_of_injOn
  intro x hx y hy e
  have := mem_range.mp (sub hx)
  have := mem_range.mp (sub hy)
  dsimp at e;omega

lemma Slice.mirror_count (i : Slice n) (sub : K ⊆ range (n+1)) :
    Slice.count (reflect n K) i.mirror=Slice.count K i := by
  have eq : i.mirror.row ∩ reflect n K=reflect n (i.row ∩ K) := by
    have := i.order
    have := i.bound
    ext x
    simp only [row,mirror,mem_inter,reflect,mem_image,mem_Icc]
    constructor
    · rintro ⟨h,y,hy,rfl⟩
      have := mem_range.mp (sub hy)
      exact ⟨y,⟨by omega,hy⟩,rfl⟩
    rintro ⟨y,⟨h,hy⟩,rfl⟩
    exact ⟨by omega,y,hy,rfl⟩
  rw [count,count,eq,reflect_card (inter_subset_right.trans sub)]

lemma Opposite.vertices_le (o : P.Opposite Q) : #P.vertices ≤ #Q.vertices := by
  apply card_le_card_of_injOn (fun i => n-i)
  · intro x hx
    obtain ⟨l,y,r,u,g⟩ := (P.vertex_iff).mp hx
    refine (Q.vertex_iff).mpr ⟨by omega,n-y,by omega,by omega,?_⟩
    rwa [← o.symm x l,← o.symm y r]
  intro x hx y hy e
  have := ((P.vertex_iff).mp hx).1
  have := ((P.vertex_iff).mp hy).1
  dsimp at e;omega

lemma Opposite.local_cover (o : P.Opposite Q) (i : Slice n) :
    covered (P.cutPath i).chords ≤ covered (Q.cutPath i.mirror).chords := by
  have := i.order
  have := i.bound
  have e : i.mirror.hi-i.mirror.lo=i.hi-i.lo := by simp [Slice.mirror];omega
  generalize hp : P.cutPath i = U
  generalize hq : Q.cutPath i.mirror = W
  -- Compare the local numbering on both sides without transporting the vertex type.
  have left (x) (l : x ≤ i.hi-i.lo) : U.v x=P.v (i.lo+x) := by rw [← hp];rfl
  have right (x) (l : x ≤ i.mirror.hi-i.mirror.lo) : W.v x=P.v (i.hi-x) := by
    rw [← hq]
    change Q.v (n-i.hi+x)=_
    rw [o _ (by omega),show n-(n-i.hi+x)=i.hi-x by omega]
  clear hp hq
  revert W
  generalize i.mirror.hi-i.mirror.lo = m at e ⊢
  subst m
  intro W right
  apply Opposite.vertices_le (P:=U) (Q:=W)
  intro x hx
  rw [right _ hx,left _ (Nat.sub_le _ _),show i.lo+(i.hi-i.lo-x)=i.hi-x by omega]
end CycleLengths.Segment
