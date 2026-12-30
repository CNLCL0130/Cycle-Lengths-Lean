import CycleLengths.CorePairs
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {T X Y : Row} {f : ℕ → ℕ} {a b i j u v r n : ℕ}

def segment (a b : ℕ) := Icc (min a b) (max a b)
def pocket (a b : ℕ) := (segment a b).erase b

lemma mem_segment : i ∈ segment a b ↔ min a b ≤ i ∧ i ≤ max a b := mem_Icc
lemma mem_pocket : i ∈ pocket a b ↔ i ≠ b ∧ min a b ≤ i ∧ i ≤ max a b := by
  rw [pocket,mem_erase,mem_segment]

lemma segment_solid (a b : ℕ) : Solid (segment a b) := by
  intro x hx y hy i hi
  exact mem_segment.mpr ⟨(mem_segment.mp hx).1.trans (mem_Icc.mp hi).1,
    (mem_Icc.mp hi).2.trans (mem_segment.mp hy).2⟩

lemma pocket_solid (a b : ℕ) : Solid (pocket a b) := by
  intro x hx y hy i hi
  rw [mem_pocket] at hx hy ⊢
  rw [mem_Icc] at hi
  omega

lemma segment_sub (z : Solid X) (l : a ∈ X) (h : b ∈ X) : segment a b ⊆ X :=
  fun _ p => z.band l h (mem_segment.mp p).1 (mem_segment.mp p).2

lemma pocket_width (cap : ∀ x, #(heads T f {x}) ≤ r) (a b : ℕ) :
    Shorten.width T f (pocket a b) ≤ apart (location T f a) (location T f b)+r+1 := by
  have z : pocket a b ⊆ Ico (min a b) (max a b+1) :=
    fun _ p => mem_Ico.mpr ⟨(mem_pocket.mp p).2.1,Nat.lt_succ_of_le (mem_pocket.mp p).2.2⟩
  apply (width_mono _ _ z).trans
  have t := exact_width T f (show min a b ≤ max a b+1 by omega)
  rw [head_step] at t
  have h := cap (max a b)
  unfold apart
  rcases le_total a b with l|l
  · rw [min_eq_left l,max_eq_right l] at t ⊢
    rw [max_eq_right l] at h;omega
  rw [min_eq_right l,max_eq_left l] at t ⊢
  rw [max_eq_left l] at h;omega

structure Rail where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving Inhabited

namespace Rail
variable {P Q : Rail}

def rev (P : Rail) : Rail := ⟨P.d,P.c,P.b,P.a⟩
def map (P : Rail) (u : ℕ → ℕ) : Rail := ⟨u P.a,u P.b,u P.c,u P.d⟩
def ordered (P : Rail) := P.a<P.b ∧ P.b<P.c ∧ P.c<P.d
def valid (P : Rail) := P.ordered ∨ P.rev.ordered
def spine (P : Rail) := segment P.b P.c
def cuts (P : Rail) := pocket P.a P.b ∪ pocket P.d P.c
def sits (P : Rail) (X : Row) := P.a ∈ X ∧ P.b ∈ X ∧ P.c ∈ X ∧ P.d ∈ X
def short (P : Rail) (T : Row) (f : ℕ → ℕ) (w : ℕ) :=
  apart (location T f P.a) (location T f P.b)<w ∧ apart (location T f P.c) (location T f P.d)<w

lemma rev_rev (P : Rail) : P.rev.rev=P := rfl
lemma rev_spine (P : Rail) : P.rev.spine=P.spine := by simp [rev,spine,segment,min_comm,max_comm]
lemma rev_cuts (P : Rail) : P.rev.cuts=P.cuts := by simp [rev,cuts,union_comm]
lemma rev_order (s : P.valid) : P.rev.valid := Or.symm s
lemma rev_sits (s : P.sits X) : P.rev.sits X := ⟨s.2.2.2,s.2.2.1,s.2.1,s.1⟩

lemma spine_sub (s : P.sits X) (z : Solid X) : P.spine ⊆ X := segment_sub z s.2.1 s.2.2.1
lemma spine_b (P : Rail) : P.b ∈ P.spine := mem_segment.mpr (by omega)
lemma spine_c (P : Rail) : P.c ∈ P.spine := mem_segment.mpr (by omega)
lemma cuts_sub (s : P.sits X) (z : Solid X) : P.cuts ⊆ X :=
  union_subset (Subset.trans (erase_subset _ _) (segment_sub z s.1 s.2.1))
    (Subset.trans (erase_subset _ _) (segment_sub z s.2.2.2 s.2.2.1))

lemma spine_free (v : P.valid) : Disjoint P.spine P.cuts := by
  apply disjoint_left.mpr
  intro i h j
  rw [spine,mem_segment] at h
  simp only [cuts,mem_union,mem_pocket] at j
  simp only [valid,ordered,rev] at v
  omega

lemma short.width {w : ℕ} (l : P.short T f w) (cap : ∀ x, #(heads T f {x}) ≤ r) :
    Shorten.width T f P.cuts ≤ 2*(w+r) := by
  apply (width_union _ _ _ _).trans
  have a := pocket_width cap P.a P.b
  have b := pocket_width cap P.d P.c
  unfold short apart at l
  unfold apart at a b
  omega

lemma cuts_guard (P : Rail) : ∃ M ⊆ P.cuts, #M ≤ 4 ∧ Guard M P.cuts := by
  obtain ⟨A,x,s,u⟩ := (pocket_solid P.a P.b).guard
  obtain ⟨B,y,t,v⟩ := (pocket_solid P.d P.c).guard
  exact ⟨_,union_subset_union x y,(card_union_le _ _).trans (by omega),u.union v⟩
end Rail
end CycleLengths.Arrangement
