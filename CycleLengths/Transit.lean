import CycleLengths.Ascending
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
open scoped Pointwise
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ}

def atSide (p : Bool) (i j : ℕ) : ℤ := if p then (i:ℤ) else j
def port (C : Tracks G a b) (p : Bool) (i j : ℕ) := if p then C.P.v i else C.Q.v j

def Transit (C : Tracks G a b) (S : Row) (f : ℕ → ℕ) (p q : Bool) (z : ℤ) :=
  ∀ i j r s, i ≤ r → r ≤ a → j ≤ s → s ≤ b → Inside S f i j (r+1) (s+1) →
    C.Leg (C.port p i j) (C.port q r s) (atSide q r s - atSide p i j + z)
      (span i r) (span j s)

variable {C : Tracks G a b} {S T : Row} {f : ℕ → ℕ}
  {p q w : Bool} {z t : ℤ} {x y : ℕ}

lemma Transit.mono (h : C.Transit S f p q z) (sub : S ⊆ T) : C.Transit T f p q z :=
  fun i j r s l u m v d => h i j r s l u m v (fun _ hx => d _ (sub hx))

lemma Transit.add (g : C.Transit S f p q z) (h : C.Transit T f q w t)
    (ns : S.Nonempty) (nt : T.Nonempty) (sep : Before f S T) :
    C.Transit (S ∪ T) f p w (z+t) := by
  intro i j r s _ ra _ sb d
  obtain ⟨u,v,_,ur,_,vs,l,m⟩ := split_box d nt sep
  obtain ⟨x,hx⟩ := ns
  obtain ⟨i1,i2,j1,j2⟩ := l _ hx
  have lx : Inside S f i j (u-1+1) (v-1+1) := by
    rwa [show u-1+1=u by omega,show v-1+1=v by omega]
  have f1 := g i j (u-1) (v-1) (by omega) (by omega) (by omega) (by omega) lx
  have f2 := h u v r s (by omega) ra (by omega) sb m
  have e : G.Adj (C.port q (u-1) (v-1)) (C.port q u v) := by
    cases q
    · have eq := C.Q.edge (v-1) (by omega)
      rw [show v-1+1=v by omega] at eq
      exact eq
    have eq := C.P.edge (u-1) (by omega)
    rw [show u-1+1=u by omega] at eq
    exact eq
  exact (f1.link e f2 (by simp only [span];intros;omega) (by simp only [span];intros;omega)).grow
    (by cases q <;> simp [atSide] <;> omega)
    (by simp only [span];intros;omega) (by simp only [span];intros;omega)

lemma straight_transit (p : Bool) : C.Transit S f p p 0 := by
  intro i j r s ir ra js sb _
  cases p
  · exact (C.second js sb).grow (by simp [atSide]) (by intros;contradiction) (fun _ g => g)
  exact (C.first ir ra).grow (by simp [atSide]) (fun _ g => g) (by intros;contradiction)

lemma jump (h : C.Fits S f) (hx : x ∈ S) :
    C.Transit S f true false ((x:ℤ)-f x+1) ∧ C.Transit S f false true ((f x:ℤ)-x+1) := by
  obtain ⟨p,q,e⟩ := h _ hx
  constructor
  · intro i j r s _ _ _ sb d
    obtain ⟨l,u,m,v⟩ := d _ hx
    have k := (simple p q e).1.extend l (Nat.le_of_lt_succ v) p sb
    unfold LR at k
    exact k.grow (by simp [atSide];omega) (by simp only [span];intros;omega)
      (by simp only [span];intros;omega)
  intro i j r s _ ra _ _ d
  obtain ⟨l,u,m,v⟩ := d _ hx
  have k := (simple p q e).2.extend (Nat.le_of_lt_succ u) m ra q le_rfl le_rfl
  unfold RL at k
  exact k.flip.grow (by simp [atSide];omega) (by simp only [span];intros;omega)
    (by simp only [span];intros;omega)

lemma switch (h : C.Fits S f) (ne : S.Nonempty) (p q : Bool) :
    ∃ z, C.Transit S f p q z := by
  obtain ⟨x,hx⟩ := ne
  cases p <;> cases q
  · exact ⟨0,straight_transit _⟩
  · exact ⟨_,(jump h hx).2⟩
  · exact ⟨_,(jump h hx).1⟩
  exact ⟨0,straight_transit _⟩

lemma detour (h : C.Fits S f) (hx : x ∈ S) (hy : y ∈ S) (xy : x < y) (d : f y ≤ f x) :
    C.Transit S f true true ((x:ℤ)-y+f x-f y+2) := by
  intro i j r s _ ra _ _ g
  obtain ⟨_,u,e⟩ := h x hx
  obtain ⟨_,_,k⟩ := h y hy
  obtain ⟨ix,xr,jx,xs⟩ := g _ hx
  obtain ⟨iy,yr,jy,ys⟩ := g _ hy
  have m := (C.first ix (by omega)).link e (C.second d u).flip
    (by intros;contradiction) (by intros;contradiction)
  have n := m.link k.symm (C.first (Nat.le_of_lt_succ yr) ra)
    (by simp only [span,void,or_false];intros;omega) (by intros;contradiction)
  exact n.grow (by simp [atSide];omega)
    (by simp only [span,void,or_false];intros;omega)
    (by simp only [span,void,false_or,or_false];intros;omega)

lemma cross_transit {m L : ℕ} (ih : InductiveBound.{u} m L) (sz : #S < m) (h : C.Fits S f)
    (pos : S.Nonempty) :
    ∃ A : Finset ℤ, #S ≤ L*#A ∧ ∀ z ∈ A, C.Transit S f true false z := by
  obtain ⟨x,hx,y,hy,u,hu,v,hv,d⟩ := extremes pos f
  have xu := Nat.le_of_lt_succ (d _ hx).2.1
  have yv := Nat.le_of_lt_succ (d _ hy).2.2.2
  obtain ⟨K,le,g⟩ := box_count ih sz h xu (h _ hu).1 yv (h _ hv).2.1 false true d
  let A := K.image (fun k : ℕ => (k:ℤ)+x-f v)
  have e : #A = #K := card_image_of_injOn (by intro i _ j _ eq;dsimp at eq;omega)
  refine ⟨A,by rwa [e],?_⟩
  intro z hz i j r s _ _ _ sb bnd
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  have w : C.LR x u (f y) (f v) k := by simpa [LR,coord] using g k hk
  have ix := (bnd _ hx).1
  have ur := (bnd _ hu).2.1
  have jy := (bnd _ hy).2.2.1
  have vs := (bnd _ hv).2.2.2
  have l := w.extend ix (Nat.le_of_lt_succ vs) (h _ hx).1 sb
  unfold LR at l
  exact l.grow (by simp [atSide];omega) (by simp only [span];intros;omega)
    (by simp only [span];intros;omega)
end CycleLengths.Links.Tracks
