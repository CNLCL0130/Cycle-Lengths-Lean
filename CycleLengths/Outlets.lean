import CycleLengths.CroppedArm
namespace CycleLengths.Shorten
open Finset SimpleGraph Mesh
variable {V : Type*} {G : SimpleGraph V} {n a d e k g h x y z : ℕ} {P : Segment G n}
    {L : List ℕ} {T M U X Y Z : Row} {p q r : Bool} {f : ℕ → ℕ} {A B : Tip → Prop}
    {R : Ribbon P x y z} {i j : Tip}

def locate (T : Row) (f : ℕ → ℕ) (L : List ℕ) (a : ℕ) (i : Tip) :=
  pos L (site T f i)-pos L a

def UsesArrow (T : Row) (f : ℕ → ℕ) (a b : ℕ) := ∃ i ∈ T, edge a b=arrow f i

structure Outlets (R : Ribbon P x y z) (T : Row) (f : ℕ → ℕ) (A B : Tip → Prop)
    (u : Tip → ℕ) : Prop where
  each : ∀ i, A i → ∃ j, R.link (u i) j ∧ R.X.v (u i)=site T f i ∧ R.Y.v j=dest T f i
  low : ∃ l m, R.link l m ∧ UsesArrow T f (R.X.v l) (R.Y.v m) ∧ ∀ i, A i ∨ B i → l<u i
  high : ∃ l m, R.link l m ∧ UsesArrow T f (R.X.v l) (R.Y.v m) ∧ ∀ i, A i ∨ B i → u i<l

lemma confined.link (t : confined T f L X Y a d e k i) (w : Wired P T f)
    (m : Arm L X a d false R.X) (v : Arm L Y e k r R.Y) :
    let u := locate T f L a
    ∃ j, R.link (u i) j ∧ R.X.v (u i)=site T f i ∧ R.Y.v j=dest T f i := by
  obtain ⟨j,l,b,eq⟩ := m.get t.1.2.1 t.2.1 t.2.2.1
  obtain ⟨j',_,s,g⟩ := v.get t.1.2.2 t.2.2.2.1 t.2.2.2.2
  have h : locate T f L a i=j := by
    unfold locate;rw [← eq,(m.atPos _ b.le).2];simp [Links.coord]
  dsimp only
  rw [h]
  exact ⟨_,⟨l,b,s,by rw [eq,g];exact w.adj t.1.1⟩,eq,g⟩

lemma Flanks.outlets (b : Flanks T f L X Y a d e k A B) (w : Wired P T f)
    (m : Arm L X a d false R.X) (v : Arm L Y e k r R.Y) :
    Outlets R T f A B (locate T f L a) := by
  refine ⟨fun _ t => (b.core _ t).link w m v,?_,?_⟩
  · obtain ⟨i,t,c⟩ := b.low
    obtain ⟨j,u,s,z⟩ := t.link w m v
    refine ⟨_,_,u,⟨_,t.1.1,by rw [s,z];exact site_edge T f i⟩,?_⟩
    intro i' hi
    have := c i' hi
    have := t.2.1
    unfold locate;omega
  obtain ⟨i,t,c⟩ := b.high
  obtain ⟨j,u,s,z⟩ := t.link w m v
  refine ⟨_,_,u,⟨_,t.1.1,by rw [s,z];exact site_edge T f i⟩,?_⟩
  intro i' hi
  have := c i' hi
  have := t.2.1
  unfold locate;omega

structure Aligned (R : Ribbon P x y z) (L : List ℕ) (X Y Z : Row)
    (p q : Bool) (a d e k g h : ℕ) : Prop where
  first : Arm L X a d false R.X
  second : Arm L Y e k (p && !q) R.Y
  third : Arm L Z g h (!(!p && q)) R.Z

lemma Aligned.anchors (v : Aligned R L X Y Z p q a d e k g h) : R.Anchors p q e k g h := by
  rw [Ribbon.Anchors,v.second.first,v.third.first]
  cases p <;> cases q <;> exact ⟨rfl,rfl⟩

lemma Aligned.contains (v : Aligned R L X Y Z p q a d e k g h) (nd : L.Nodup) (r : Phase) :
    R.Contains (gapsAt L (ports r a d e k g h)) := by
  intro u hu he hg
  rw [rotated_gaps]
  rcases hu with ⟨i,l,s,rfl⟩|⟨j,l,rfl⟩|⟨j,l,rfl⟩
  · exact .inl (v.first.internal l s nd)
  · have : j ≠ 0 := fun e => he (congrArg _ e)
    exact .inr (.inl (v.second.internal (by omega) l nd))
  have : j ≠ 0 := fun e => hg (congrArg _ e)
  exact .inr (.inr (v.third.internal (by omega) l nd))

theorem Selected.align {w : ℕ} (s : Selected P T f L X Y Z A B p q a d e k g h)
    (l : Reroute P L) (t : Intact (n+1) U L) (v : Rooms (n+1) w T f M U X Y Z) :
    ∃ x y z, ∃ R : Ribbon P x y z, Aligned R L X Y Z p q a d e k g h := by
  obtain ⟨_,C,xc⟩ := arm_exists l (v.x.run t) s.x false
  obtain ⟨_,D,yd⟩ := arm_exists l (v.y.run t) s.y (p && !q)
  obtain ⟨_,E,ze⟩ := arm_exists l (v.z.run t) s.z (!(!p && q))
  exact ⟨_,_,_,⟨C,D,E,xc.separate yd v.xy,xc.separate ze v.xz,yd.separate ze v.yz⟩,xc,yd,ze⟩
end CycleLengths.Shorten
