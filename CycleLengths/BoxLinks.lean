import CycleLengths.Independent
import CycleLengths.Linear
namespace CycleLengths.Shorten
open Finset SimpleGraph Links
variable {A T Z : Row} {n a b x y d : ℕ} {f : ℕ → ℕ} {H : SimpleGraph ℕ}
    {C : Tracks H x y} {U : ℕ → ℕ → Prop}

def Represents (C : Tracks H x y) (T : Row) (f : ℕ → ℕ) :=
  ∀ i ∈ T, ∃ j k, C.Valid j k ∧ edge (C.P.v j) (C.Q.v k)=arrow f i

lemma Represents.sub (t : Represents C T f) (s : A ⊆ T) : Represents C A f :=
  fun _ hi => t _ (s hi)

lemma Represents.fit (t : Represents C T f) (m : Independent T f) :
    ∃ S g, C.Fits S g ∧ #S=#T ∧ Set.InjOn g ↑S := by
  classical
  choose! a b v eq using t
  have ij := m.inj (u:=fun i => C.P.v (a i)) (v:=fun i => C.Q.v (b i)) eq
  have ax : Set.InjOn a ↑T := fun _ ha _ hb e => ij.1 ha hb (congrArg C.P.v e)
  have by' : Set.InjOn b ↑T := fun _ ha _ hb e => ij.2 ha hb (congrArg C.Q.v e)
  have ex (i) (hi : i ∈ T.image a) := mem_image.mp hi
  choose! g u l using ex
  refine ⟨T.image a,fun i => b (g i),?_,card_image_of_injOn ax,?_⟩
  · intro i hi
    have w := v (g i) (u _ hi)
    rw [l _ hi] at w
    exact w
  intro i hi j hj e
  exact (l _ hi).symm.trans ((congrArg a (by' (u _ hi) (u _ hj) e)).trans (l _ hj))

theorem Represents.unit (t : Represents C T f) (s : T ⊆ Z)
    (cap : ∀ i, #(heads Z f {i}) ≤ d) (big : 10*(d+1) ≤ #T)
    (u : C.Differences U) (v : C.reverseFirst.Differences U) : Two U 1 := by
  obtain ⟨A,a,h,q⟩ := independent cap s (k:=5) (by omega)
  obtain ⟨S,g,p,eq,i⟩ := (t.sub a).fit q
  exact Tracks.unit_difference p (eq.symm ▸ h) i u v

theorem Represents.many (t : Represents C T f) :
    #T ≤ 2*Links.cost*#(C.P.joined C.Q) := by
  classical
  let S := C.P.heads C.Q
  let B := C.Q.heads C.P
  have sub : T ⊆ S.image C.P.v ∪ B.image C.Q.v := by
    intro i hi
    obtain ⟨j,k,⟨a,b,c⟩,e⟩ := t _ hi
    rcases arrow_start e with q|q
    · exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (by omega),k,b,c⟩,q⟩)
    exact mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr
      ⟨mem_range.mpr (by omega),j,a,c.symm⟩,q⟩)
  have l : #S ≤ Links.cost*#(C.P.joined C.Q) :=
    Tracks.close_induction (#S+1) C S (Nat.lt_succ_self _) (Subset.refl _)
  have r : #B ≤ Links.cost*#(C.Q.joined C.P) :=
    Tracks.close_induction (#B+1) ⟨C.Q,C.P,fun _ g _ h => (C.sep _ h _ g).symm⟩ B
      (Nat.lt_succ_self _) (Subset.refl _)
  rw [C.joined_swap] at r
  have v := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans l) (card_image_le.trans r)))
  rwa [Nat.mul_assoc,two_mul]

namespace Ribbon
variable {V : Type*} {G : SimpleGraph V} {z i j c e g h N : ℕ}
    {P : Segment G n} {R : Ribbon P x y z} {S : Row}

def InBox (R : Ribbon P x y z) (a b : ℕ) (T : Row) (f : ℕ → ℕ) :=
  ∀ i ∈ T, ∃ j k, a ≤ j ∧ j ≤ b ∧ R.link j k ∧ edge (R.X.v j) (R.Y.v k)=arrow f i

lemma Box.represents (u : R.Box a b) (t : R.InBox a b T f) :
    Represents u.tracks T f := by
  intro i hi
  obtain ⟨j,k,v,w,h,e⟩ := t i hi
  have y := h.2.2.1
  have p : u.tracks.P.v (j-a)=R.X.v j := by
    change R.X.v (a+(j-a))=_
    rw [Nat.add_sub_of_le v]
  have q : u.tracks.Q.v k=R.Y.v k := by
    change R.Y.v (0+k)=_
    rw [Nat.zero_add]
  refine ⟨j-a,k,⟨by omega,by omega,?_⟩,?_⟩
  · rw [p,q];exact h.2.2.2
  rw [p,q];exact e

lemma Table.transfer (t : R.Table N S) (B : Row) (v : ℕ)
    (use : ∀ k ∈ B, R.Path (k+v)) (high : 3 ≤ v) : #B ≤ #S := by
  have step (k) (hk : k ∈ B) : ∃ s ∈ S, s+(k+v)=N := t _ (by omega) (use _ hk)
  choose! g h e using step
  apply card_le_card_of_injOn g h
  intro i hi j hj eq
  have := e i hi
  have := e j hj
  omega

lemma Offers.differences (o : R.Offers N U) (C : Tracks (indexGraph P) a b) (v : ℕ)
    (use : ∀ k ∈ C.P.joined C.Q, R.Path (k+v)) (high : 3 ≤ v) : C.Differences U := by
  obtain ⟨S,t,m⟩ := o
  intro i hi j hj
  obtain ⟨u,hu,x⟩ := t _ (by omega) (use i hi)
  obtain ⟨w,hw,y⟩ := t _ (by omega) (use j hj)
  exact ⟨u,w,m _ hu _ hw,by omega⟩

theorem Box.count (u : R.Box a b) (t : R.InBox a b T f) (v : R.swap.link c e)
    (l : c<a) (w : R.Table N S) : #T ≤ 2*Links.cost*#S := by
  apply (u.represents t).many.trans
  apply Nat.mul_le_mul_left
  apply w.transfer _ (1+(a-c)+(e+1)) _ (by omega)
  intro k hk
  convert u.left_path v l hk using 1
  omega

theorem Box.unit (u : R.Box a b) (t : R.InBox a b T f) (v : R.swap.link c e)
    (l : c<a) (w : R.swap.link g h) (r : b<g) (m : R.Offers N U)
    (s : T ⊆ Z) (cap : ∀ i, #(heads Z f {i}) ≤ d) (big : 10*(d+1) ≤ #T) : Two U 1 := by
  apply (u.represents t).unit s cap big
  · apply m.differences _ (1+(a-c)+(e+1)) _ (by omega)
    intro k hk
    convert u.left_path v l hk using 1
    omega
  apply m.differences _ (1+(g-b)+(h+1)) _ (by omega)
  intro k hk
  convert u.right_path w r hk using 1
  omega
end Ribbon
end CycleLengths.Shorten
