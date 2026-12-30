import CycleLengths.FrameWitness
namespace CycleLengths.Shorten
open Finset Mesh
variable {S A B T : Row} {X Y : ℕ → ℕ} {n r q d : ℕ} {C W F : Row} {i j : ℕ}

def lowEnd (T : Row) (f : ℕ → ℕ) (i : ℕ) := min (location T f i) (onHead T f i)
def highEnd (T : Row) (f : ℕ → ℕ) (i : ℕ) := max (location T f i) (onHead T f i)
def tailSide (T : Row) (f : ℕ → ℕ) (i : ℕ) := decide (onHead T f i<location T f i)

lemma tailPosition (T : Row) (f : ℕ → ℕ) (i : ℕ) :
    chosen (lowEnd T f) (highEnd T f) (tailSide T f) i = location T f i := by
  simp only [chosen,endpoint,lowEnd,highEnd,tailSide,decide_eq_true_eq]
  split <;> omega

lemma apart_loc (T f) (h : i ≤ j) :
    location T f i+(j-i) ≤ location T f j := by
  rw [exact_width _ _ h,width,Nat.card_Ico]
  omega

def Partners (W F D : Row) (n : ℕ) (A B : Row) (X Y : ℕ → ℕ) (z : ℕ → Bool) (i j : ℕ) :=
  (Featured A X Y n W F i ∧ targets X Y (level F) i=targets X Y (level F) j ∧ z i=z j) ∨
   Frame B X Y n F D (i,z i) (j,z j)

structure StartSet (W F D : Row) (n r d H : ℕ) (A B T : Row)
    (X Y : ℕ → ℕ) (z : ℕ → Bool) : Prop where
  sub : B ⊆ A
  use : T ⊆ B
  clear : margins B X Y D r
  large : 2*H+1<48*d*#T
  has : ∀ i ∈ T, Featured A X Y n W F i
  partners : ∀ i ∈ T, ∀ j ∈ T, Partners W F D n A B X Y z i j
  spread : ∀ i ∈ T, ∀ j ∈ T, chosen X Y z j < chosen X Y z i + H

theorem choose_starts {L : Ladder} (fit : L.Fits n d) (m : Matching A X Y n)
    (hp : 0<q) (fine : L.fine=ticks n q)
    (h : deep q (2*d) ≤ n) (margin : 2*d*deep q (2*d)*(2*r+1) ≤ n)
    (long : ∀ i ∈ A, level L.outer (X i)<level L.outer (Y i))
    (many : n ≤ d*#(L.available A X Y)) (z : ℕ → Bool) :
    ∃ B T : Row, StartSet L.outer L.fine (ticks n (deep q (2*d))) n r d (unitWidth n (deep q (2*d)))
      A B T X Y z := by
  classical
  let D := ticks n (deep q (2*d))
  let U := L.available A X Y
  let bad := touch U X Y (strips D r)
  let B := U \ bad
  have t : U ⊆ A := filter_subset _ _
  have u : B ⊆ U := sdiff_subset
  have s := Subset.trans u t
  have cost := (remove_cost U bad).trans ((m.sub t).trim D r)
  have v : 2*d*#(U \ B) ≤ n := by
    have w : #D ≤ deep q (2*d) := ticks_bound _ _
    have g := Nat.mul_le_mul_left (2*d) (cost.trans (Nat.mul_le_mul_right (2*r+1) w))
    rw [← Nat.mul_assoc] at g
    exact g.trans margin
  have size : n ≤ 2*d*#B := by
    have l := congrArg (fun y => 2*d*y) (card_sdiff_add_card_eq_card u)
    dsimp only at l
    rw [Nat.mul_add] at l
    change n ≤ d*#U at many
    linarith
  obtain ⟨T,k,large,w⟩ := many_starts hp h (m.sub s) size z
  have has (i) (hi : i ∈ T) : Featured A X Y n L.outer L.fine i :=
    Ladder.Hit.featured (mem_filter.mp (u (k hi))).2 fit m long
  obtain ⟨f,g,_⟩ := deep_bounds hp (2*d)
  have near : Finer n L.fine D := by rw [fine];exact Plan.refine_ticks hp (hp.trans_le g) f n
  have l (i) (hi : i ∈ B) := fit.outer_fine.lt (m.fit _ (s hi)).1 (m.fit _ (s hi)).2 (long _ (s hi))
  refine ⟨B,T,s,k,?_,by rw [show 48*d=24*(2*d) by omega];exact large,has,?_,?_⟩
  · intro i hi
    exact ⟨fun a => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨u hi,.inl a⟩),
      fun a => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨u hi,.inr a⟩)⟩
  · intro i hi j hj
    obtain ⟨e,p⟩ := w i hi j hj
    rw [← fine] at p
    by_cases same : endCell X Y L.fine (i,z i)=endCell X Y L.fine (j,z j)
    · have a := near _ (m.chosen_lt z (s (k hi))) _ (m.chosen_lt z (s (k hj))) e
      have y := same_targets (l _ (k hi)) (l _ (k hj)) a same
      exact .inl ⟨has _ hi,y.2,y.1⟩
    exact .inr (p.frame (m.sub s) (Finer.refl _ _) near (Finer.refl _ _) l same)
  intro i hi j hj
  exact narrow (hp.trans_le g) n _ (m.chosen_lt z (s (k hi))) _ (m.chosen_lt z (s (k hj)))
    (w _ hi _ hj).1
end CycleLengths.Shorten
