import CycleLengths.PhaseOrder
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n a d e g h k : ℕ} {P : Segment G n}
    {T X Y Z : Row} {f : ℕ → ℕ} {L : List ℕ} {A B : Tip → Prop} {i j : Tip}

def confined (T : Row) (f : ℕ → ℕ) (L : List ℕ) (X Y : Row) (a d e k : ℕ) (i : Tip) :=
  wire T f X Y i ∧ pos L a<pos L (site T f i) ∧ pos L (site T f i)<pos L d ∧
    pos L e<pos L (dest T f i) ∧ pos L (dest T f i)<pos L k

structure Flanks (T : Row) (f : ℕ → ℕ) (L : List ℕ) (X Y : Row) (a d e k : ℕ)
    (A B : Tip → Prop) : Prop where
  core : ∀ i, A i → confined T f L X Y a d e k i
  low : ∃ i, confined T f L X Y a d e k i ∧ ∀ j, A j ∨ B j → pos L (site T f i)<pos L (site T f j)
  high : ∃ i, confined T f L X Y a d e k i ∧ ∀ j, A j ∨ B j → pos L (site T f j)<pos L (site T f i)

def inOrder (L : List ℕ) (X : Row) (a d : ℕ) := a ∈ X ∧ d ∈ X ∧ pos L a<pos L d

structure Selected (P : Segment G n) (T : Row) (f : ℕ → ℕ) (L : List ℕ) (X Y Z : Row)
    (A B : Tip → Prop) (p q : Bool) (a d e k g h : ℕ) : Prop where
  x : inOrder L X a d
  y : inOrder L Y e k
  z : inOrder L Z g h
  fixed : Fixed P p q a d e k g h
  one : Flanks T f L X Y a d e k A B
  two : Flanks T f L X Z a d g h B A

def earlyAt (p : Bool) (x y : ℕ) := if p then x else y

lemma earlyAt.mem {p : Bool} (u : a ∈ X) (v : d ∈ X) : earlyAt p a d ∈ X := by
  unfold earlyAt;split <;> assumption

lemma between_order {p : Bool} {i j k l m : ℕ} (u : earlier p (pos L i) (pos L j))
    (v : earlier p (pos L j) (pos L k)) (s : earlier p (pos L k) (pos L l))
    (t : earlier p (pos L l) (pos L m)) :
    pos L (earlyAt p i m)<pos L j ∧ pos L j<pos L (earlyAt p m i) ∧
    pos L (earlyAt p i m)<pos L k ∧ pos L k<pos L (earlyAt p m i) ∧
    pos L (earlyAt p i m)<pos L l ∧ pos L l<pos L (earlyAt p m i) := by
  cases p <;> simp [earlier,earlyAt] at * <;> omega

set_option maxHeartbeats 800000 in
lemma Pattern.flanks {u v s t : Tip × Tip} {p q : Bool}
    (ai : A i) (bj : B j) (m : ∀ i, A i → wire T f X Y i)
    (hu : wire T f X Y u.1) (hv : wire T f X Y v.1)
    (hs : wire T f X Y s.1) (ht : wire T f X Y t.1)
    (l : groupStep (pos L ∘ site T f) (pos L ∘ dest T f) (p,q) u v)
    (r : groupStep (pos L ∘ site T f) (pos L ∘ dest T f) (p,q) s t)
    (w : ∀ i, A i → ∀ j, B j → groupStep (pos L ∘ site T f) (pos L ∘ dest T f) (p,q) v (i,j) ∧
      groupStep (pos L ∘ site T f) (pos L ∘ dest T f) (p,q) (i,j) s)
    (la : pos L a ≤ max (pos L (site T f u.1)) (pos L (site T f u.2)))
    (rd : min (pos L (site T f t.1)) (pos L (site T f t.2)) ≤ pos L d) :
    let e := earlyAt p (dest T f u.1) (dest T f t.1)
    let k := earlyAt p (dest T f t.1) (dest T f u.1)
    inOrder L Y e k ∧ Flanks T f L X Y a d e k A B := by
  have row (i') (hi : A i') := between_order l.2.1 (w i' hi j bj).1.2.1
    (w i' hi j bj).2.2.1 r.2.1
  have z := row _ ai
  have x := l.1
  have y := r.1
  have line (k) (hk : A k ∨ B k) :
      pos L (site T f v.1)<pos L (site T f k) ∧ pos L (site T f k)<pos L (site T f s.1) := by
    rcases hk with e|e
    · have a := (w _ e _ bj).1.1
      have b := (w _ e _ bj).2.1
      simp only [Function.comp_apply] at a b
      omega
    have a := (w _ ai _ e).1.1
    have b := (w _ ai _ e).2.1
    simp only [Function.comp_apply] at a b
    omega
  have := line _ (.inl ai)
  simp only [Function.comp_apply] at x y
  dsimp only
  refine ⟨⟨earlyAt.mem hu.2.2 ht.2.2,earlyAt.mem ht.2.2 hu.2.2,z.1.trans z.2.1⟩,?_,?_,?_⟩
  · intro k hk
    have := line _ (.inl hk)
    exact ⟨m _ hk,by omega,by omega,(row _ hk).2.2.1,(row _ hk).2.2.2.1⟩
  · exact ⟨_,⟨hv,by omega,by omega,z.1,z.2.1⟩,fun _ e => (line _ e).1⟩
  exact ⟨_,⟨hs,by omega,by omega,z.2.2.2.2⟩,fun _ e => (line _ e).2⟩
end CycleLengths.Shorten
