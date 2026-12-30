import CycleLengths.Intact
namespace CycleLengths.Shorten
open Finset Mesh
variable {n w i j : ℕ} {L : List ℕ} {X Y Z M U T : Row} {f : ℕ → ℕ} {A B : Tip → Prop}

def FirstIn (L : List ℕ) (X Y : Row) :=
  ∀ i ∈ X, ∀ j ∈ Y, pos L i<pos L j

def InPhase (L : List ℕ) (X Y Z : Row) : Phase → Prop
  | .xyz => FirstIn L X Y ∧ FirstIn L Y Z
  | .yzx => FirstIn L Y Z ∧ FirstIn L Z X
  | .zxy => FirstIn L Z X ∧ FirstIn L X Y

lemma Run.left (x : Run L X) (hi : i ∈ X) (hj : j ∈ L) (out : j ∉ X)
    (l : pos L i < pos L j) : ∀ k ∈ X, pos L k < pos L j := by
  intro k hk
  by_contra! z
  have h := (x.between hi hk l.le z).1
  rw [read_pos hj] at h
  exact out h

lemma Run.order (x : Run L X) (y : Run L Y) (d : Disjoint X Y)
    (hi : i ∈ X) (hj : j ∈ Y) (l : pos L i<pos L j) : FirstIn L X Y := by
  intro a ha b hb
  have m := x.left hi (y.mem _ hj) (disjoint_left.mp d.symm hj) l a ha
  by_contra! w
  have h := (y.between hb hj w m.le).1
  rw [read_pos (x.mem _ ha)] at h
  exact disjoint_left.mp d ha h

lemma Run.triple (x : Run L X) (y : Run L Y) (z : Run L Z) (xy : Disjoint X Y)
    (xz : Disjoint X Z) (yz : Disjoint Y Z) (a : X.Nonempty) (b : Y.Nonempty) (c : Z.Nonempty) :
    (∃ r, InPhase L X Y Z r) ∨ (∃ r, InPhase L X Z Y r) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  obtain ⟨k,hk⟩ := c
  have ne {E F : Row} {a b : ℕ} (e : Run L E) (f : Run L F) (d : Disjoint E F)
      (m : a ∈ E) (n : b ∈ F) : pos L a ≠ pos L b :=
    fun h => disjoint_left.mp d m (((List.idxOf_inj (e.mem _ m) (f.mem _ n)).mp h).symm ▸ n)
  have ij := ne x y xy hi hj
  have ik := ne x z xz hi hk
  have jk := ne y z yz hj hk
  rcases lt_or_gt_of_ne ij with p|p
  · rcases lt_or_gt_of_ne jk with q|q
    · exact .inl ⟨.xyz,x.order y xy hi hj p,y.order z yz hj hk q⟩
    rcases lt_or_gt_of_ne ik with t|t
    · exact .inr ⟨.xyz,x.order z xz hi hk t,z.order y yz.symm hk hj q⟩
    exact .inl ⟨.zxy,z.order x xz.symm hk hi t,x.order y xy hi hj p⟩
  rcases lt_or_gt_of_ne ik with q|q
  · exact .inr ⟨.zxy,y.order x xy.symm hj hi p,x.order z xz hi hk q⟩
  rcases lt_or_gt_of_ne jk with t|t
  · exact .inl ⟨.yzx,y.order z yz hj hk t,z.order x xz.symm hk hi q⟩
  exact .inr ⟨.yzx,z.order y yz.symm hk hj t,y.order x xy.symm hj hi p⟩

lemma Rooms.swap (h : Rooms n w T f M U X Y Z) : Rooms n w T f M U X Z Y :=
  ⟨h.x,h.z,h.y,h.xz,h.xy,h.yz.symm⟩

lemma Window.run (s : Window n w T f M U X) (l : Intact n U L) : Run L X :=
  l.run s.solid s.fit s.fresh

def Staged (T : Row) (f : ℕ → ℕ) (L : List ℕ) (X Y Z : Row) (A B : Tip → Prop) :=
  (∃ r, InPhase L X Y Z r) ∧ Pattern (wire T f X Y) (wire T f X Z) A B
    (pos L ∘ site T f) (pos L ∘ dest T f)

theorem Rooms.stage (h : Rooms n w T f M U X Y Z) (l : Intact n U L)
    (t : Pattern (wire T f X Y) (wire T f X Z) A B (site T f) (dest T f)) :
    Staged T f L X Y Z A B ∨ Staged T f L X Z Y B A := by
  have x := h.x.run l
  have y := h.y.run l
  have z := h.z.run l
  obtain ⟨p,s⟩ := x.sign
  obtain ⟨q,m⟩ := y.sign
  obtain ⟨r,k⟩ := z.sign
  have a : Sign (fun i => wire T f X Y i ∨ wire T f X Z i) (site T f) (pos L ∘ site T f) p := by
    intro i hi j hj
    apply s
    · exact hi.elim (fun e => e.2.1) (fun e => e.2.1)
    exact hj.elim (fun e => e.2.1) (fun e => e.2.1)
  have b : Sign (wire T f X Y) (dest T f) (pos L ∘ dest T f) q :=
    fun _ v _ u => m _ v.2.2 _ u.2.2
  have c : Sign (wire T f X Z) (dest T f) (pos L ∘ dest T f) r :=
    fun _ v _ u => k _ v.2.2 _ u.2.2
  have pat := t.reorder a b c
  obtain ⟨i,hi⟩ := t.1
  obtain ⟨j,hj⟩ := t.2.1
  have u := t.2.2.1 i hi
  have v := t.2.2.2.1 j hj
  exact (x.triple y z h.xy h.xz h.yz ⟨_,u.2.1⟩ ⟨_,u.2.2⟩ ⟨_,v.2.2⟩).imp
    (fun e => ⟨e,pat⟩) (fun e => ⟨e,pat.swap⟩)
end CycleLengths.Shorten
