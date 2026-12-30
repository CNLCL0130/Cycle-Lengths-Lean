import CycleLengths.Counting
import CycleLengths.PairBound
namespace CycleLengths.Segment
open SimpleGraph Finset Links
variable {V : Type*} {G : SimpleGraph V} {n h k : ℕ} {P : Segment G n} {K : Row}

structure Duo (n : ℕ) where
  L : Slice n
  R : Slice n
  gap : L.hi < R.lo
  deriving DecidableEq

def Duo.width (X : Duo n) := X.L.hi-X.L.lo+(X.R.hi-X.R.lo)+1
def Duo.count (K : Row) (X : Duo n) := Slice.count K X.L+Slice.count K X.R
def Duo.outer (X : Duo n) : Slice n :=
  ⟨X.L.lo,X.R.hi,X.L.order.trans (X.gap.le.trans X.R.order),X.R.bound⟩
def Duo.inner (X : Duo n) : Slice n :=
  ⟨X.L.hi,X.R.lo,X.gap.le,X.R.order.trans X.R.bound⟩

def tracks (P : Segment G n) (X : Duo n) :
    Tracks G (X.L.hi-X.L.lo) (X.R.hi-X.R.lo) where
  P := P.cutPath X.L
  Q := crop P X.R.order X.R.bound true
  sep := by
    intro i hi j hj e
    have l := coord_bounds X.L.order false hi
    have r := coord_bounds X.R.order true hj
    have := P.inj _ _ (l.2.trans X.L.bound) (r.2.trans X.R.bound) e
    have := X.gap
    omega

noncomputable def throughSet (P : Segment G n) (X : Duo n) :=
  (P.tracks X).P.joined (P.tracks X).Q
noncomputable def dual (P : Segment G n) (X : Duo n) := (P.tracks X).costs

def coeff := 448*Links.cost

structure Live (P : Segment G n) (X : Duo n) (K : Row) (h : ℕ) : Prop where
  size : X.width+1 ≤ h
  link : ∃ x y, (P.tracks X).Valid x y
  covered : X.count K ≤ (P.tracks X).covered

variable {X : Duo n}

lemma Duo.capacity (X : Duo n) (K : Row) : X.count K ≤ X.width+1 := by
  have l := card_le_card (show X.L.row ∩ K ⊆ X.L.row from inter_subset_left)
  have r := card_le_card (show X.R.row ∩ K ⊆ X.R.row from inter_subset_left)
  rw [X.L.card,Slice.size] at l
  rw [X.R.card,Slice.size] at r
  unfold Duo.count Slice.count width;omega

lemma Live.spec (r : P.Live X K h) :
    Paired.Specs X.width (X.count K) coeff (P.throughSet X) (P.dual X) := by
  classical
  refine ⟨Nat.succ_pos _,X.capacity K,?_,Tracks.zero_cost,?_,
    r.covered.trans (P.tracks X).lemma3_5_first,?_⟩
  · intro t ht
    obtain ⟨l,w,_,len,_⟩ := mem_filter.mp ht
    have pos : t ≠ 0 := fun z => (P.tracks X).sep 0 (Nat.zero_le _) 0 (Nat.zero_le _)
      (w.eq_of_length_eq_zero (len.trans z))
    have := mem_range.mp l
    unfold Duo.width;omega
  · intro j hj
    exact mem_range.mp (mem_filter.mp hj).1
  exact fun d dp div => r.covered.trans (Tracks.lemma3_5_second dp div r.link)

lemma Live.exists (r : P.Live X K h) : (P.throughSet X).Nonempty := by
  obtain ⟨x,y,e⟩ := r.link
  exact ⟨_,Tracks.direct e⟩

lemma through_piece (ht : k ∈ P.throughSet X) :
    P.Piece X.L.lo X.R.hi k (fun i => X.L.lo ≤ i ∧ i ≤ X.R.hi) := by
  classical
  obtain ⟨_,w,p,e,u⟩ := mem_filter.mp ht
  have l : (P.tracks X).P.v 0 = P.v X.L.lo := by simp [tracks,cutPath,crop,coord]
  have r : (P.tracks X).Q.v 0 = P.v X.R.hi := by simp [tracks,crop,coord]
  unfold Piece
  rw [← l,← r]
  refine ⟨w,p,e,?_⟩
  intro x hx
  have := X.gap
  have := X.L.order
  have := X.R.order
  rcases u _ hx with ⟨i,hi,z⟩|⟨i,hi,z⟩
  · have m := coord_bounds X.L.order false hi
    exact ⟨_,m.2.trans X.L.bound,by omega,z⟩
  have m := coord_bounds X.R.order true hi
  exact ⟨_,m.2.trans X.R.bound,by omega,z⟩

lemma through_save (r : P.Live X K h) (ht : k ∈ P.throughSet X) :
    P.Saving X.L.lo X.R.hi (X.R.hi-X.L.lo-k) := by
  have := (r.spec.link _ ht).2
  have := X.gap
  have := X.L.order
  have := X.R.order
  unfold Duo.width at *
  exact ⟨k,by omega,through_piece ht⟩
end CycleLengths.Segment
