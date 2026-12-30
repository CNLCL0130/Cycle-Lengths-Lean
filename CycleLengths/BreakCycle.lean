import CycleLengths.MarkedCut
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G (n+1)} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

variable {p q : ℕ → ℕ}

variable {F : C.Forest} {A B : Row}

def line (C : RingOrder G (n+1)) (hz : z<n+1) : Segment G n where
  v := C.atP z
  inj _ _ a b e := C.distinct hz (Nat.lt_succ_of_le a) (Nat.lt_succ_of_le b) e
  edge i _ := C.along z i

lemma line_closes (C : RingOrder G (n+1)) (hz : z<n+1) : Closes (line C hz) := by
  have h := C.along z n
  rw [← C.periodic] at h
  exact h.symm

def relabel (n z : ℕ) (X : Row) := X.image (shift (n+1) z)
def pointTo (n z : ℕ) (q : ℕ → ℕ) (i : ℕ) := shift (n+1) z (q (rot (n+1) z i))

lemma relabel_sub (n z X) : relabel n z X ⊆ range (n+1) := by
  intro i h
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))

lemma shift_inj (hz : z<n+1) (u : i<n+1) (v : j<n+1) (e : shift (n+1) z i=shift (n+1) z j) :
    i=j := (shift_undo hz u).symm.trans ((congrArg (rot _ z) e).trans (shift_undo hz v))

lemma relabel_size (hz : z<n+1) (s : X ⊆ range (n+1)) : #(relabel n z X)=#X :=
  card_image_of_injOn fun _ h _ g => shift_inj hz (mem_range.mp (s h)) (mem_range.mp (s g))

lemma relabel_dis (hz : z<n+1) (s : X ⊆ range (n+1)) (t : Y ⊆ range (n+1))
    (e : Disjoint X Y) : Disjoint (relabel n z X) (relabel n z Y) := by
  apply disjoint_left.mpr
  intro i hi m
  obtain ⟨x,h,rfl⟩ := mem_image.mp hi
  obtain ⟨y,g,eq⟩ := mem_image.mp m
  have := shift_inj hz (mem_range.mp (t g)) (mem_range.mp (s h)) eq
  exact disjoint_left.mp e h (this ▸ g)

lemma shift_first (hz : z<n+1) : shift (n+1) z z=0 := by
  rw [shift,show z+(n+1)-z=n+1 by omega,Nat.mod_self]

lemma point_read (hz : z<n+1) (s : x<n+1) (q : ℕ → ℕ) :
    pointTo n z q (shift (n+1) z x)=shift (n+1) z (q x) := by
  rw [pointTo,shift_undo hz s]

lemma line_read (hz : z<n+1) (s : x<n+1) (C : RingOrder G (n+1)) :
    (line C hz).v (shift (n+1) z x)=C.v x := congrArg _ (shift_undo hz s)

lemma no_successor (hz : z<n+1) (a : x<n+1) (b : y<n+1) (e : C.IsChord x y) :
    shift (n+1) z x+1 ≠ shift (n+1) z y := by
  intro h
  have u := rot_shift hz x 1
  rw [h,shift_undo hz b] at u
  have := e.2
  unfold rot at u
  by_cases k : x+1<n+1
  · rw [Nat.mod_eq_of_lt k] at u;omega
  rw [show x+1=n+1 by omega,Nat.mod_self] at u
  omega

lemma line_chord (hz : z<n+1) (a : x<n+1) (b : y<n+1) (e : C.IsChord x y) :
    InnerEdge (line C hz) (shift (n+1) z x) (shift (n+1) z y) := by
  have adj : G.Adj ((line C hz).v (shift (n+1) z x)) ((line C hz).v (shift (n+1) z y)) := by
    rw [line_read hz a,line_read hz b];exact e.1
  have ne : shift (n+1) z x ≠ shift (n+1) z y := fun h => adj.ne (congrArg _ h)
  have := no_successor hz a b e
  have := no_successor hz b a (show C.IsChord y x from ⟨e.1.symm,e.2.symm⟩)
  exact ⟨by omega,adj⟩
end CycleLengths.Cutting
