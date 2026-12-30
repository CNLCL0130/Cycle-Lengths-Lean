import CycleLengths.SpanWidth
namespace CycleLengths.Arrangement
open Finset Mesh Shorten

abbrev Tile := BoxName × ℕ × ℕ
def boxes (T : Row) (f : ℕ → ℕ) (C : ℕ → BoxName) (D : Row) :=
  square C (lowEnd T f) (highEnd T f) D

def sideOrder (o : Bool) (X Y : Row) := if o then Ahead X Y else Ahead Y X

structure Sides (n : ℕ) (M : Row) (G : Finset BoxName) (U V : BoxName → Row) : Prop where
  pieces : ∀ a ∈ G, Piece n (U a) ∧ Piece n (V a) ∧ Disjoint (U a) M ∧ Disjoint (V a) M ∧
    Ahead (U a) (V a)
  separate : ∀ a ∈ G, ∀ b ∈ G, a ≠ b →
    Far (U a) (U b) ∧ Far (U a) (V b) ∧ Far (V a) (U b) ∧ Far (V a) (V b)

structure Raw (n w : ℕ) (T : Row) (f : ℕ → ℕ) (M A : Row) (C : ℕ → Tile)
    (L R : Tile → Row) (U V : BoxName → Row) (O : BoxName → Bool) : Prop where
  sub : A ⊆ T
  sides : Sides n M (A.image (fun i => (C i).1)) U V
  pairs : ∀ a ∈ A.image C, Piece n (L a) ∧ Piece n (R a) ∧ L a ⊆ U a.1 ∧ R a ⊆ V a.1 ∧
    Shorten.width T f (L a) ≤ w ∧ Shorten.width T f (R a) ≤ w
  occupied : ∀ i ∈ A, lowSite T f i ∈ L (C i) ∧ highSite T f i ∈ R (C i)
  straight : ∀ a ∈ A.image C, ∀ b ∈ A.image C, a.1=b.1 → a ≠ b →
    (Ahead (L a) (L b) ∧ sideOrder (O a.1) (R a) (R b)) ∨
    (Ahead (L b) (L a) ∧ sideOrder (O a.1) (R b) (R a))

variable {A T M D : Row} {n r w : ℕ} {f : ℕ → ℕ} {C : ℕ → BoxName} {O : BoxName → Bool}

lemma positioned_sides (v : Placed n r T f A (lowEnd T f) (lowSite T f))
    (u : Placed n r T f A (highEnd T f) (highSite T f))
    (l : ApartBoxes A C (lowEnd T f) (highEnd T f) r)
    (s : ∀ i ∈ A, lowSite T f i ∉ M ∧ highSite T f i ∉ M)
    (m : freeSides A C (lowEnd T f) (M.image (location T f)))
    (p : freeSides A C (highEnd T f) (M.image (location T f))) :
    Sides n M (A.image C) (spanAt A C (lowSite T f)) (spanAt A C (highSite T f)) := by
  constructor
  · intro a ha
    refine ⟨span_piece v.bound ha,span_piece u.bound ha,v.free (fun _ h => (s _ h).1) m _,
      u.free (fun _ h => (s _ h).2) p _,?_⟩
    exact span_ahead (fun _ hi _ hj e k => v.lt u hi hj (l.gap _ hi _ hj (e.trans k.symm)))
  intro a _ b _ ne
  exact ⟨v.far v l.left l.left ne,v.far u l.lr l.rl ne,u.far v l.rl l.lr ne,
    u.far u l.right l.right ne⟩

lemma span_ordered {a b : Tile} (v : Placed n r T f A (lowEnd T f) (lowSite T f))
    (u : Placed n r T f A (highEnd T f) (highSite T f))
    (z : Separated A C (lowEnd T f) (highEnd T f) O D r)
    (e : a.1=b.1) (t : leftSquare (O a.1) a b) :
    let Q := boxes T f C D
    Ahead (spanAt A Q (lowSite T f) a) (spanAt A Q (lowSite T f) b) ∧
    sideOrder (O a.1) (spanAt A Q (highSite T f) a) (spanAt A Q (highSite T f) b) := by
  intro Q
  have both (i) (hi : i ∈ A) (j) (hj : j ∈ A) (ai : Q i=a) (bj : Q j=b) :
      lowSite T f i < lowSite T f j ∧ earlier (O a.1) (highSite T f i) (highSite T f j) := by
    have eq : C i=a.1 := congrArg Prod.fst ai
    have eq' : C j=b.1 := congrArg Prod.fst bj
    have step : leftSquare (O (C i)) (Q i) (Q j) := by rw [ai,bj,eq];exact t
    obtain ⟨x,y⟩ := z _ hi _ hj (eq.trans (e.trans eq'.symm)) step
    rw [eq] at y
    exact ⟨v.lt v hi hj x,u.order u hi hj y⟩
  refine ⟨span_ahead (fun _ hi _ hj x y => (both _ hi _ hj x y).1),?_⟩
  cases k : O a.1
  · apply span_ahead
    intro i hi j hj x y
    have m := (both j hj i hi y x).2
    rw [k] at m;exact m
  apply span_ahead
  intro i hi j hj x y
  have m := (both i hi j hj x y).2
  rw [k] at m;exact m

theorem raw_sides (u : Arrows (n+1) T f) (cap : ∀ x, #(heads T f {x}) ≤ r)
    (sub : A ⊆ T) (cut : Narrow (2*(n+1)) D w)
    (l : ApartBoxes A C (lowEnd T f) (highEnd T f) r)
    (z : Separated A C (lowEnd T f) (highEnd T f) O D r)
    (s : ∀ i ∈ A, lowSite T f i ∉ M ∧ highSite T f i ∉ M)
    (m : freeSides A C (lowEnd T f) (M.image (location T f)))
    (p : freeSides A C (highEnd T f) (M.image (location T f))) :
    let Q := boxes T f C D
    Raw n (w+2*r) T f M A Q (spanAt A Q (lowSite T f)) (spanAt A Q (highSite T f))
      (spanAt A C (lowSite T f)) (spanAt A C (highSite T f)) O := by
  intro Q
  have v : Placed n r T f A (lowEnd T f) (lowSite T f) := place u cap sub false
  have t : Placed n r T f A (highEnd T f) (highSite T f) := place u cap sub true
  refine ⟨sub,positioned_sides v t l s m p,?_,fun _ h => ⟨span_self _ _ h,span_self _ _ h⟩,?_⟩
  · intro a ha
    exact ⟨span_piece v.bound ha,span_piece t.bound ha,span_sub (fun _ _ e => congrArg Prod.fst e),
      span_sub (fun _ _ e => congrArg Prod.fst e),v.width cap cut ha
        (fun _ _ _ _ e => congrArg (fun i : Tile => i.2.1) e),
      t.width cap cut ha (fun _ _ _ _ e => congrArg (fun i : Tile => i.2.2) e)⟩
  intro a _ b _ e ne
  rcases square_cases e ne (O a.1) with x|y
  · exact .inl (span_ordered v t z e x)
  right
  rw [e] at y ⊢
  exact span_ordered v t z e.symm y
end CycleLengths.Arrangement
