import CycleLengths.Sweep
namespace CycleLengths.Links
open Finset SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ}

def coord (i j : ℕ) (rev : Bool) (t : ℕ) := if rev then j-t else i+t
def index (i j : ℕ) (rev : Bool) (t : ℕ) := if rev then j-t else t-i

lemma coord_bounds {i j k : ℕ} (h : i ≤ j) (r : Bool) (g : k ≤ j-i) :
    i ≤ coord i j r k ∧ coord i j r k ≤ j := by cases r <;> simp [coord] <;> omega

lemma unindex {i j x : ℕ} (r : Bool) (l : i ≤ x) (m : x ≤ j) :
    index i j r x ≤ j-i ∧ coord i j r (index i j r x) = x := by
  cases r <;> simp [index,coord] <;> omega

def crop (P : Segment G a) {i j : ℕ} (h : i ≤ j) (u : j ≤ a) (r : Bool) : Segment G (j-i) where
  v := fun k => P.v (coord i j r k)
  inj := by
    intro x y l m e
    have := P.inj _ _ ((coord_bounds h r l).2.trans u) ((coord_bounds h r m).2.trans u) e
    cases r <;> simp [coord] at this <;> omega
  edge := by
    intro k hk
    cases r
    · simp only [coord, Bool.false_eq_true, if_false,← Nat.add_assoc]
      exact P.edge _ (by omega)
    simp only [coord,if_true]
    have e := (P.edge (j-(k+1)) (by omega)).symm
    rwa [show j-(k+1)+1=j-k by omega] at e

namespace Tracks
variable {C : Tracks G a b} {i j r s n L : ℕ} {S : Row} {f : ℕ → ℕ}

def InductiveBound (n L : ℕ) :=
  ∀ {V : Type u} {G : SimpleGraph V} {a b : ℕ} (C : Tracks G a b)
    (T : Row), #T < n → T ⊆ C.P.heads C.Q → #T ≤ L*#(C.P.joined C.Q)

def box (C : Tracks G a b) (l : i ≤ r) (u : r ≤ a) (m : j ≤ s) (v : s ≤ b)
    (p q : Bool) : Tracks G (r-i) (s-j) where
  P := crop C.P l u p
  Q := crop C.Q m v q
  sep := fun _ hx _ hy => C.sep _ ((coord_bounds l p hx).2.trans u)
    _ ((coord_bounds m q hy).2.trans v)

lemma fit_box (h : C.Fits S f) (l : i ≤ r) (u : r ≤ a) (m : j ≤ s) (v : s ≤ b)
    (p q : Bool) (sub : Inside S f i j (r+1) (s+1)) :
    ∃ T : Row, #T = #S ∧ T ⊆ (C.box l u m v p q).P.heads (C.box l u m v p q).Q := by
  classical
  have pos (x) (hx : x ∈ S) := unindex p (sub _ hx).1 (Nat.le_of_lt_succ (sub _ hx).2.1)
  refine ⟨S.image (index i r p),card_image_of_injOn ?_,?_⟩
  · intro x hx y hy e
    exact (pos x hx).2.symm.trans ((congrArg (coord i r p) e).trans (pos y hy).2)
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨le,eq⟩ := pos x hx
  obtain ⟨le',eq'⟩ := unindex q (sub _ hx).2.2.1 (Nat.le_of_lt_succ (sub _ hx).2.2.2)
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),index j s q (f x),le',?_⟩
  change G.Adj (C.P.v (coord i r p _)) (C.Q.v (coord j s q _))
  rw [eq,eq']
  exact (h x hx).2.2

lemma box_count (ih : InductiveBound.{u} n L) (sz : #S < n)
    (h : C.Fits S f) (l : i ≤ r) (u : r ≤ a) (m : j ≤ s) (v : s ≤ b)
    (p q : Bool) (sub : Inside S f i j (r+1) (s+1)) :
    ∃ K : Row, #S ≤ L*#K ∧ ∀ t ∈ K,
      C.Leg (C.P.v (coord i r p 0)) (C.Q.v (coord j s q 0)) t (span i r) (span j s) := by
  classical
  let D := C.box l u m v p q
  obtain ⟨U,c,d⟩ := fit_box h l u m v p q sub
  have le := ih D U (by omega) d
  refine ⟨D.P.joined D.Q, c ▸ le,?_⟩
  intro t ht
  obtain ⟨_,w,g,e,a⟩ := mem_filter.mp ht
  refine ⟨w,g,by rw [e],?_⟩
  intro x hx
  rcases a x hx with ⟨k,hk,y⟩|⟨k,hk,y⟩
  · exact .inl ⟨_,(coord_bounds l p hk).2.trans u,coord_bounds l p hk,y⟩
  exact .inr ⟨_,(coord_bounds m q hk).2.trans v,coord_bounds m q hk,y⟩

lemma extremes (h : S.Nonempty) (f : ℕ → ℕ) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ r ∈ S, ∃ s ∈ S, Inside S f i (f j) (r+1) (f s+1) := by
  obtain ⟨i,hi,l⟩ := exists_min_image S id h
  obtain ⟨r,hr,u⟩ := exists_max_image S id h
  obtain ⟨j,hj,m⟩ := exists_min_image S f h
  obtain ⟨s,hs,v⟩ := exists_max_image S f h
  exact ⟨i,hi,j,hj,r,hr,s,hs,fun _ hx =>
    ⟨l _ hx,Nat.lt_succ_of_le (u _ hx),m _ hx,Nat.lt_succ_of_le (v _ hx)⟩⟩
end Tracks
end CycleLengths.Links
