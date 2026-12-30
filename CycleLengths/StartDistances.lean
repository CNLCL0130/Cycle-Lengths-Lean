import CycleLengths.ChosenStarts
namespace CycleLengths.Shorten
open Finset Mesh
variable {A B T Z : Row} {f : ℕ → ℕ} {X Y : ℕ → ℕ} {n r q d H : ℕ} {C W D F : Row}
  {i j : ℕ} {U : ℕ → ℕ → Prop}

lemma StartSet.nonempty {z : ℕ → Bool} (s : StartSet W F D n r d H A B T X Y z) : T.Nonempty := by
  have h := s.large
  exact card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt h))

lemma StartSet.distances (s : StartSet W F D n r d H A B T
    (lowEnd Z f) (highEnd Z f) (tailSide Z f)) :
    ∃ i ∈ T, ∃ E : Row, 2*H+1<48*d*#E ∧ (∀ x ∈ E, x ≤ H) ∧
      ∀ x ∈ E, ∃ j ∈ T, i ≤ j ∧ x=j-i := by
  obtain ⟨i,hi,v⟩ := exists_min_image T id s.nonempty
  have g (j) (hj : j ∈ T) : i ≤ j := v j hj
  let a := fun j => j-i
  have p : Set.InjOn a ↑T := by
    intro k hk l hl eq
    have := g _ hk
    have := g _ hl
    unfold a at eq;omega
  refine ⟨i,hi,T.image a,by rw [card_image_of_injOn p];exact s.large,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have y := s.spread _ hi _ hj
    rw [tailPosition,tailPosition] at y
    have := apart_loc Z f (g _ hj)
    unfold a;omega
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact ⟨j,hj,g j hj,rfl⟩

theorem StartSet.generators (s : StartSet W F D n r d H A B T
    (lowEnd Z f) (highEnd Z f) (tailSide Z f))
    (p : ∀ i ∈ T, ∀ j ∈ T, i<j →
      Partners W F D n A B (lowEnd Z f) (highEnd Z f) (tailSide Z f) i j → Two U (j-i)) :
    ∃ E : Row, (∀ x ∈ E, Two U x) ∧ (∀ x ∈ E, x ≤ H) ∧ 2*H+1<48*d*#E := by
  obtain ⟨i,hi,E,a,b,c⟩ := s.distances
  refine ⟨E,?_,b,a⟩
  intro x hx
  obtain ⟨j,hj,l,rfl⟩ := c _ hx
  rcases lt_or_eq_of_le l with g|g
  · exact p _ hi _ hj g (s.partners _ hi _ hj)
  rw [g,Nat.sub_self]
  exact (Word.nil 0).increase (by decide)

theorem StartSet.word (s : StartSet W F D n r d H A B T
    (lowEnd Z f) (highEnd Z f) (tailSide Z f))
    (one : Two U 1)
    (p : ∀ i ∈ T, ∀ j ∈ T, i<j →
      Partners W F D n A B (lowEnd Z f) (highEnd Z f) (tailSide Z f) i j → Two U (j-i))
    (h : j ≤ H) : Word U (2*j) 0 (288*d) := by
  obtain ⟨E,g,b,a⟩ := s.generators p
  rw [show 288*d=6*(48*d) by omega]
  exact short_word one g b a h

lemma Arrows.sorted {m : ℕ} (a : Arrows m Z f) : Matching Z (lowEnd Z f) (highEnd Z f) (2*m) :=
  a.matching.ordered

def scaleEnd (p d : ℕ) := deep (Plan.endSize p d) (2*d)
def stretchBound (p d : ℕ) := 2*d*scaleEnd p d

structure StartData (Z : Row) (f : ℕ → ℕ) (M E : Row) (p d r n : ℕ) (A B T : Row) : Prop where
  sub : A ⊆ Z
  ready : Screened A (lowEnd Z f) (highEnd Z f) (ticks n p) (ticks n (Plan.endSize p d)) M E r n d
  starts : StartSet (ticks n p) (ticks n (Plan.endSize p d)) (ticks n (scaleEnd p d))
    n r d (unitWidth n (scaleEnd p d)) A B T (lowEnd Z f) (highEnd Z f) (tailSide Z f)

lemma start_data {p : ℕ} {M E : Row} (hp : 0<p) (hd : 0<d)
    (big : stretchBound p d*(2*r+1) ≤ n)
    (m : Matching Z (lowEnd Z f) (highEnd Z f) n)
    (a : Plan.Abundant Z (lowEnd Z f) (highEnd Z f) M E n d r p) :
    ∃ A B T, StartData Z f M E p d r n A B T := by
  obtain ⟨A,s,l,v⟩ := a
  have y := hp.trans_le (Plan.first p d (8*d)).1
  have size : scaleEnd p d ≤ n := by
    unfold stretchBound at big
    exact ((Nat.le_mul_of_pos_left _ (show 0<2*d by omega)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans big
  have h := (deep_bounds y (2*d)).2.1.trans size
  obtain ⟨B,T,w⟩ := choose_starts (Plan.fits hp hd h) (m.sub s) y rfl size big l.long v (tailSide Z f)
  exact ⟨A,B,T,s,l,w⟩
end CycleLengths.Shorten
