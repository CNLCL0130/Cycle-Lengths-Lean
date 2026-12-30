import CycleLengths.Spans
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {κ : Type*} {A T M D : Row} {f X Y x y : ℕ → ℕ} {i j n r w : ℕ}
    {a b : κ} {C : ℕ → κ}

structure Placed (n r : ℕ) (T : Row) (f : ℕ → ℕ) (A : Row) (X x : ℕ → ℕ) : Prop where
  bound : ∀ i ∈ A, x i ≤ n
  fit : ∀ i ∈ A, X i<2*(n+1)
  range : ∀ i ∈ A, location T f (x i) ≤ X i ∧ X i<location T f (x i+1)
  near : ∀ i ∈ A, X i ≤ location T f (x i)+r

def lowSite (T f i) := site T f (i,false)
def highSite (T f i) := site T f (i,true)

lemma place (u : Arrows (n+1) T f) (cap : ∀ x, #(heads T f {x}) ≤ r)
    (s : A ⊆ T) (p : Bool) :
    Placed n r T f A (fun i => symb T f (i,p)) (fun i => site T f (i,p)) := by
  have a (i) (h : i ∈ A) := u.site_lt (i:=(i,p)) (s h)
  have b (i) (h : i ∈ A) := site_range (i:=(i,p)) (s h) f
  refine ⟨fun _ h => Nat.le_of_lt_succ (a _ h),?_,b,?_⟩
  · exact fun i h => (b _ h).2.trans_le (((loc_mono _ _).monotone (a _ h)).trans u.limit)
  intro i hi
  have h := (b _ hi).2
  rw [head_step] at h
  have := cap (site T f (i,p))
  omega

lemma Placed.lt (v : Placed n r T f A X x) (u : Placed n r T f A Y y)
    (hi : i ∈ A) (hj : j ∈ A) (l : X i+r<Y j) : x i<y j := by
  by_contra! bad
  have := (loc_mono T f).monotone bad
  have := (v.range _ hi).1
  have := u.near _ hj
  omega

lemma Placed.order (v : Placed n r T f A X x) (u : Placed n r T f A Y y)
    (hi : i ∈ A) (hj : j ∈ A) {o : Bool} (l : lead o r (X i) (Y j)) :
    earlier o (x i) (y j) := by
  cases o
  · exact u.lt v hj hi l
  exact v.lt u hi hj l

variable [DecidableEq κ]

lemma Placed.free {C : ℕ → BoxName} (v : Placed n r T f A X x) (ok : ∀ i ∈ A, x i ∉ M)
    (e : freeSides A C X (M.image (location T f))) (a : BoxName) :
    Disjoint (spanAt A C x a) M := by
  apply disjoint_left.mpr
  intro z h m
  obtain ⟨i,hi,j,hj,eq,eq',l,p⟩ := mem_span.mp h
  have low := lt_of_le_of_ne l (fun k => ok i hi (k.symm ▸ m))
  exact e _ hi _ hj (eq.trans eq'.symm) _ (mem_image_of_mem _ m)
    ((v.range i hi).2.le.trans ((loc_mono _ _).monotone low))
    (((loc_mono _ _).monotone p).trans (v.range j hj).1)

lemma Placed.far (v : Placed n r T f A X x) (u : Placed n r T f A Y y)
    (h : Isolated A C X Y r) (g : Isolated A C Y X r) (ne : a ≠ b) :
    Far (spanAt A C x a) (spanAt A C y b) := by
  apply solid_order (span_solid _ _ _ _) (span_solid _ _ _ _)
  apply disjoint_left.mpr
  intro z m p
  obtain ⟨i,hi,j,hj,ix,jx,l,q⟩ := mem_span.mp m
  obtain ⟨i',hi',j',hj',iy,jy,l',q'⟩ := mem_span.mp p
  rcases le_total (X i) (Y i') with e|e
  · have t := h i hi j hj i' hi' i' hi' (ix.trans jx.symm) rfl (by rwa [ix,iy]) e
    exact not_lt_of_ge (l'.trans q) (v.lt u hj hi' t)
  have t := g i' hi' j' hj' i hi i hi (iy.trans jy.symm) rfl (by rw [iy,ix];exact ne.symm) e
  exact not_lt_of_ge (l.trans q') (u.lt v hj' hi t)

lemma Placed.width (v : Placed n r T f A X x) (cap : ∀ x, #(heads T f {x}) ≤ r)
    (cut : Narrow (2*(n+1)) D w) (ha : a ∈ A.image C)
    (common : ∀ i ∈ A, ∀ j ∈ A, C i=C j → level D (X i)=level D (X j)) :
    Shorten.width T f (spanAt A C x a) ≤ w+2*r := by
  rw [show w+2*r=w+r+r by omega]
  apply width_small cap (span_piece v.bound ha).ne
  intro k hk t ht
  obtain ⟨i,hi,_,_,p,_,l,_⟩ := mem_span.mp hk
  obtain ⟨_,_,j,hj,_,q,_,u⟩ := mem_span.mp ht
  have := (loc_mono T f).monotone l
  have := (loc_mono T f).monotone u
  have := v.near _ hi
  have := (v.range _ hj).1
  have := cut _ (v.fit _ hi) _ (v.fit _ hj) (common _ hi _ hj (p.trans q.symm))
  omega
end CycleLengths.Arrangement
