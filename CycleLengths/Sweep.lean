import CycleLengths.Extend
namespace CycleLengths.Links
open Finset SimpleGraph
open scoped Pointwise
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {S T U : Row} {f : ℕ → ℕ}

def Inside (S : Row) (f : ℕ → ℕ) (i j r s : ℕ) :=
  ∀ x ∈ S, i ≤ x ∧ x < r ∧ j ≤ f x ∧ f x < s

lemma split_box {i j r s : ℕ} (h : Inside (S ∪ T) f i j r s)
    (ne : T.Nonempty) (d : Before f S T) :
    ∃ x y : ℕ, i ≤ x ∧ x < r ∧ j ≤ y ∧ y < s ∧ Inside S f i j x y ∧ Inside T f x y r s := by
  obtain ⟨x,hx,mx⟩ := exists_min_image T id ne
  obtain ⟨z,hz,mz⟩ := exists_min_image T f ne
  have p := h x (mem_union_right S hx)
  have q := h z (mem_union_right S hz)
  refine ⟨x,f z,p.1,p.2.1,q.2.2.1,q.2.2.2,?_,?_⟩
  · intro u hu
    have g := h _ (mem_union_left T hu)
    exact ⟨g.1,(d _ hu _ hx).1,g.2.2.1,(d _ hu _ hz).2⟩
  intro u hu
  have g := h _ (mem_union_right S hu)
  exact ⟨mx _ hu,g.2.1,mz _ hu,g.2.2.2⟩

def sums (S : Row) (f : ℕ → ℕ) : Finset ℤ := S.image (fun i : ℕ => (i:ℤ) + f i + 1)
lemma sums_mem {x : ℕ} (h : x ∈ S) (f : ℕ → ℕ) : (x:ℤ) + f x + 1 ∈ sums S f :=
  mem_image.mpr ⟨x,h,rfl⟩

namespace Tracks
variable (C : Tracks G a b)

/-- A saving is certified by its action on every subsequent joining path. -/
def Sweep (S : Row) (f : ℕ → ℕ) (z : ℤ) :=
  ∀ i j r s : ℕ, i ≤ r → j ≤ s → r ≤ a → s ≤ b → Inside S f i j r s →
    ∀ t : ℤ, C.Turn r s (t-r-s) → C.Turn i j (t-z-i-j)

def Allows (S : Row) (f : ℕ → ℕ) (J : Finset ℤ) :=
  0 ∈ J ∧ ∀ z ∈ J, C.Sweep S f z

variable {C} {z z' t : ℤ} {J K : Finset ℤ} {x y u v : ℕ}
lemma sweep_zero : C.Sweep S f 0 := by
  intro i j r s p q a b _ k h
  have l := h.move p q a b
  rwa [show k-0-i-j = (r:ℤ)-i+s-j+(k-r-s) by omega]

lemma Sweep.mono (h : C.Sweep S f z) (sub : S ⊆ T) : C.Sweep T f z :=
  fun i j r s p q a b d => h i j r s p q a b (fun _ hx => d _ (sub hx))

lemma Sweep.add (h : C.Sweep S f z) (g : C.Sweep T f z') (d : Before f S T)
    (ne : T.Nonempty) : C.Sweep (S ∪ T) f (z+z') := by
  intro i j r s _ _ a b u t q
  obtain ⟨x,y,l,r',m,s',p,w⟩ := split_box u ne d
  have e := h i j x y l m (by omega) (by omega) p (t-z')
    (g x y r s r'.le s'.le a b w t q)
  rwa [show t-(z+z')-i-j=t-z'-z-i-j by omega]

lemma Allows.mono (h : C.Allows S f J) (sub : S ⊆ T) : C.Allows T f J :=
  ⟨h.1,fun z hz => (h.2 z hz).mono sub⟩

lemma Allows.add (h : C.Allows S f J) (g : C.Allows T f K) (d : Before f S T)
    (ne : T.Nonempty) : C.Allows (S ∪ T) f (J+K) := by
  refine ⟨by simpa using add_mem_add h.1 g.1,?_⟩
  intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp ht
  exact (h.2 _ hx).add (g.2 _ hy) d ne

lemma sweep_cross (h : C.Fits S f) (px : x ∈ S) (py : y ∈ S) (pu : u ∈ S) (pv : v ∈ S)
    (xy : x < y) (uv : f u < f v) (l : C.LR x x (f v) (f v) z)
    (w : C.RL y y (f u) (f u) z') :
    C.Sweep S f ((y:ℤ)-x+f v-f u-z-z') := by
  intro i j r s _ _ ra sb bnd t g
  have a1 := bnd _ px
  have a2 := bnd _ py
  have a3 := bnd _ pu
  have a4 := bnd _ pv
  have q := bridge (l.extend a1.1 (show f v ≤ s-1 by omega) (h _ px).1 (by omega))
    (w.extend (show y ≤ r-1 by omega) a3.2.2.1 (by omega)
      (h _ pu).2.1 le_rfl le_rfl) g a1.1 xy a2.2.1 ra a3.2.2.1 uv a4.2.2.2 sb
  convert q using 1
  omega

lemma two_link (h : C.Fits S f) (px : x ∈ S) (py : y ∈ S)
    (xy : x < y) (uv : f y < f x) :
    C.Sweep S f ((y:ℤ)-x+f x-f y-2) := by
  obtain ⟨p,q,g⟩ := h _ px
  obtain ⟨r,s,w⟩ := h _ py
  rw [show (y:ℤ)-x+f x-f y-2 = (y:ℤ)-x+f x-f y-1-1 by omega]
  exact sweep_cross h px py py px xy uv (simple p q g).1 (simple r s w).2

lemma cut_left {d e : ℕ} (h : C.Fits S f) (px : x ∈ S)
    (bounds : ∀ i j r s, Inside S f i j r s → y < r ∧ j ≤ f u)
    (xy : x < d) (dy : d ≤ y) (uv : f u ≤ e) (ev : e < f x)
    (w : C.RL d y (f u) e z) :
    C.Sweep S f ((y:ℤ)-x+f x-f u-1-z) := by
  intro i j r s _ _ ra sb bnd t g
  have a1 := bnd _ px
  obtain ⟨a2,a3⟩ := bounds _ _ _ _ bnd
  obtain ⟨p,q,ed⟩ := h _ px
  have l := (simple p q ed).1
  have k := bridge (l.extend a1.1 (show f x ≤ s-1 by omega) p (by omega))
    (w.extend (show y ≤ r-1 by omega) a3 (by omega) (by omega) dy uv)
    g a1.1 xy (by omega) ra (by omega) ev a1.2.2.2 sb
  convert k using 1
  omega

lemma cut_right {d e : ℕ} (h : C.Fits S f) (py : y ∈ S)
    (bounds : ∀ i j r s, Inside S f i j r s → i ≤ x ∧ f v < s)
    (xd : x ≤ d) (dy : d < y) (ue : f y < e) (ev : e ≤ f v)
    (w : C.LR x d e (f v) z) :
    C.Sweep S f ((y:ℤ)-x+f v-f y-1-z) := by
  intro i j r s _ _ ra sb bnd t g
  have a1 := bnd _ py
  obtain ⟨a2,a3⟩ := bounds _ _ _ _ bnd
  obtain ⟨p,q,ed⟩ := h _ py
  have l := (simple p q ed).2
  have k := bridge (w.extend a2 (show f v ≤ s-1 by omega) (by omega) (by omega))
    (l.extend (show y ≤ r-1 by omega) a1.2.2.1 (by omega) q le_rfl le_rfl)
    g (by omega) dy a1.2.1 ra a1.2.2.1 ue (by omega) sb
  convert k using 1
  omega

lemma sums_bound (h : C.Fits S f) (g : C.Allows T f J) (d : Before f T S) :
    #(sums S f - J) ≤ #(C.P.joined C.Q) := by
  have go (k : ℤ) (hk : k ∈ sums S f - J) : C.Turn 0 0 k := by
    obtain ⟨v,hv,z,hz,rfl⟩ := mem_sub.mp hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have m := Turns h hi le_rfl le_rfl
    have t := g.2 z hz 0 0 i (f i) (Nat.zero_le _) (Nat.zero_le _) (h _ hi).1 (h _ hi).2.1
      (fun x hx => ⟨Nat.zero_le _,(d x hx i hi).1,Nat.zero_le _,(d x hx i hi).2⟩)
      ((i:ℤ)+f i+1) (by convert m using 1;omega)
    simpa using t
  refine card_le_card_of_injOn Int.toNat ?_ ?_
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := (go x hx).mem
    simpa
  intro x hx y hy eq
  obtain ⟨k,_,rfl⟩ := (go x hx).mem
  obtain ⟨l,_,rfl⟩ := (go y hy).mem
  omega
end Tracks
end CycleLengths.Links
