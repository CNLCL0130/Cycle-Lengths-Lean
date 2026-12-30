import CycleLengths.Intervals
namespace CycleLengths.Shorten
open Finset SimpleGraph Mesh
variable {V : Type*} {G : SimpleGraph V} {n a b c d i j k x y : ℕ} {P : Segment G n}
    {L : List ℕ} {X Y : Row} {r s : Bool} {C : Segment (indexGraph P) x}
    {D : Segment (indexGraph P) y}

def Reroute.indices (v : Reroute P L) : Segment (indexGraph P) (L.length-1) where
  v := entry L
  inj := by
    intro i j p q e
    rw [entry_eq (v.index _ p),entry_eq (v.index _ q)] at e
    exact v.simple.getElem_inj_iff.mp e
  edge := v.path.edge

structure Arm (L : List ℕ) (X : Row) (a b : ℕ) (r : Bool) (C : Segment (indexGraph P) x) : Prop where
  run : Run L X
  ends : inOrder L X a b
  len : x=pos L b-pos L a
  atPos : ∀ i ≤ x, C.v i ∈ X ∧ pos L (C.v i)=Links.coord (pos L a) (pos L b) r i

lemma arm_exists (v : Reroute P L) (w : Run L X) (o : inOrder L X a b) (r : Bool) :
    ∃ x, ∃ C : Segment (indexGraph P) x, Arm L X a b r C := by
  have z := pos_lt (w.mem _ o.2.1)
  refine ⟨_,Links.crop v.indices o.2.2.le (show pos L b ≤ L.length-1 by omega) r,w,o,rfl,?_⟩
  intro i hi
  have e := Links.coord_bounds o.2.2.le r hi
  exact w.between o.1 o.2.1 e.1 e.2

lemma Arm.separate (m : Arm L X a b r C) (p : Arm L Y c d s D) (h : Disjoint X Y) : Separate C D := by
  intro i hi j hj e
  exact disjoint_left.mp h (m.atPos i hi).1 (e.symm ▸ (p.atPos j hj).1)

lemma Arm.first (m : Arm L X a b r C) : C.v 0=if r then b else a := by
  have e := m.atPos 0 (Nat.zero_le _)
  have s := m.run.mem _ e.1
  cases r
  · exact (List.idxOf_inj s (m.run.mem _ m.ends.1)).mp (by simpa [Links.coord,pos] using e.2)
  exact (List.idxOf_inj s (m.run.mem _ m.ends.2.1)).mp (by simpa [Links.coord,pos] using e.2)

lemma Arm.last (m : Arm L X a b r C) : C.v x=if r then a else b := by
  have e := m.atPos x le_rfl
  have s := m.run.mem _ e.1
  have g := m.ends.2.2
  have v := m.len
  cases r
  · apply (List.idxOf_inj s (m.run.mem _ m.ends.2.1)).mp
    change pos L (C.v x)=pos L b
    rw [e.2];simp [Links.coord];omega
  apply (List.idxOf_inj s (m.run.mem _ m.ends.1)).mp
  change pos L (C.v x)=pos L a
  rw [e.2];simp [Links.coord];omega

lemma Arm.isometry (m : Arm L X a b r C) (hi : i ≤ x) (hj : j ≤ x) :
    apart (C.v i) (C.v j)=apart i j := by
  have p := m.atPos _ hi
  have q := m.atPos _ hj
  rw [← m.run.iso _ p.1 _ q.1,p.2,q.2]
  have := m.len
  cases r <;> simp only [Links.coord,apart,if_true,Bool.false_eq_true,if_false] <;> omega

lemma Arm.internal (m : Arm L X a b r C) (hi : 0 < i) (lo : i<x) (nd : L.Nodup) :
    C.v i ∈ gapAt L a b := by
  obtain ⟨u,e⟩ := m.atPos _ lo.le
  rw [gap_mem (m.run.mem _ m.ends.2.1) nd,e]
  have := m.len
  exact ⟨m.run.mem _ u,by cases r <;> simp [Links.coord] <;> omega⟩

lemma Arm.get (m : Arm L X a b r C) (mi : i ∈ X) (l : pos L a<pos L i) (u : pos L i<pos L b) :
    ∃ k, 0<k ∧ k<x ∧ C.v k=i := by
  let k := Links.index (pos L a) (pos L b) r (pos L i)
  have z : 0<k ∧ k<x := by
    have := m.len
    cases r <;> simp [k,Links.index] <;> omega
  obtain ⟨p,e⟩ := m.atPos _ z.2.le
  exact ⟨_,z.1,z.2,(List.idxOf_inj (m.run.mem _ p) (m.run.mem _ mi)).mp
    (e.trans (Links.unindex r l.le u.le).2)⟩

lemma Arm.up (m : Arm L X a b false C) (hi : i ≤ x) (hj : j ≤ x) :
    pos L (C.v i)<pos L (C.v j) ↔ i<j := by
  rw [(m.atPos _ hi).2,(m.atPos _ hj).2];simp [Links.coord]
end CycleLengths.Shorten
