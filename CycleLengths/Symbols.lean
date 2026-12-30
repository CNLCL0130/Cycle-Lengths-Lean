import CycleLengths.OrientStars
namespace CycleLengths.Shorten
open Finset Mesh
variable {T I : Row} {n x y a b m : ℕ} {f : ℕ → ℕ}

structure Arrows (n : ℕ) (T : Row) (f : ℕ → ℕ) : Prop where
  sub : T ⊆ range n
  fit : ∀ x ∈ T, f x<n

def location (T : Row) (f : ℕ → ℕ) (x : ℕ) := x+#(T.filter fun i => f i<x)
def onHead (T : Row) (f : ℕ → ℕ) (x : ℕ) :=
  location T f (f x) + 1 + #((heads T f {f x}).filter (· < x))

lemma head_step (T f x) : location T f (x+1)=location T f x+1+#(heads T f {x}) := by
  let D := T.filter fun i => f i<x
  have eq : (T.filter fun i => f i<x+1) = D ∪ heads T f {x} := by
    ext i
    simp only [D,heads,mem_filter,mem_union,mem_singleton,← and_or_left];exact and_congr_right (fun _ => by omega)
  have dis : Disjoint D (heads T f {x}) := by
    apply disjoint_left.mpr
    intro a ha hb
    have := (mem_filter.mp ha).2
    have := mem_singleton.mp (mem_filter.mp hb).2;omega
  unfold location
  rw [eq,card_union_of_disjoint dis];unfold D;omega

lemma loc_mono (T f) : StrictMono (location T f) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [head_step];omega

lemma loc_start (T f) : location T f 0=0 := by simp [location]

lemma Arrows.end_pos (a : Arrows n T f) : location T f n=n+#T := by
  rw [location,filter_true_of_mem a.fit]

lemma Arrows.limit (a : Arrows n T f) : location T f n ≤ 2*n := by
  have h := card_le_card a.sub
  rw [card_range] at h
  rw [a.end_pos];omega

lemma rank_lt (h : x ∈ I) : #(I.filter (· < x)) < #I := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun e => lt_irrefl x (mem_filter.mp (e h)).2⟩

lemma rank_inc (h : x ∈ I) (u : x<y) : #(I.filter (· < x)) < #(I.filter (· < y)) := by
  apply card_lt_card
  refine ⟨fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_trans (mem_filter.mp hx).2 u⟩,?_⟩
  exact fun s => lt_irrefl x (mem_filter.mp (s (mem_filter.mpr ⟨h,u⟩))).2

lemma head_pos (h : x ∈ T) :
    location T f (f x)<onHead T f x ∧ onHead T f x<location T f (f x+1) := by
  have v : x ∈ heads T f {f x} := mem_filter.mpr ⟨h,mem_singleton_self _⟩
  have := rank_lt v
  unfold onHead;rw [head_step];omega

lemma head_diff (h : x ∈ T) (i : ℕ) : location T f i ≠ onHead T f x := by
  have v := head_pos (f:=f) h
  rcases le_or_gt i (f x) with g|g
  · exact ((loc_mono _ _).monotone g |>.trans_lt v.1).ne
  exact (v.2.trans_le ((loc_mono _ _).monotone g)).ne'

lemma head_inc (h : x ∈ T) (z : f x=f y) (u : x<y) : onHead T f x<onHead T f y := by
  have a : x ∈ heads T f {f y} := mem_filter.mpr ⟨h,mem_singleton.mpr z⟩
  unfold onHead;rw [z]
  exact Nat.add_lt_add_left (rank_inc a u) _

lemma head_inj (T f) : Set.InjOn (onHead T f) ↑T := by
  intro x hx y hy e
  have v := head_pos (f:=f) hx
  have w := head_pos (f:=f) hy
  rcases lt_trichotomy (f x) (f y) with l|l|l
  · exact False.elim (((v.2.trans_le ((loc_mono T f).monotone l)).trans w.1).ne e)
  · rcases lt_trichotomy x y with g|g|g
    · exact False.elim ((head_inc hx l g).ne e)
    · exact g
    exact False.elim ((head_inc hy l.symm g).ne e.symm)
  exact False.elim (((w.2.trans_le ((loc_mono T f).monotone l)).trans v.1).ne e.symm)

def vertices (n : ℕ) (T : Row) (f : ℕ → ℕ) := (range n).image (location T f)
def tokens (T : Row) (f : ℕ → ℕ) := T.image (onHead T f)

lemma token_dis (n T f) : Disjoint (vertices n T f) (tokens T f) := by
  apply disjoint_left.mpr
  intro i h g
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  obtain ⟨y,hy,e⟩ := mem_image.mp g
  exact head_diff hy x e.symm

theorem Arrows.line (a : Arrows n T f) :
    vertices n T f ∪ tokens T f=range (n+#T) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    rw [← a.end_pos,mem_range]
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact loc_mono _ _ (mem_range.mp hi)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (head_pos hi).2.trans_le ((loc_mono _ _).monotone (a.fit _ hi))
  rw [card_union_of_disjoint (token_dis _ _ _),vertices,tokens,card_image_of_injOn (head_inj _ _),
    card_image_of_injective _ (loc_mono _ _).injective,card_range,card_range]
end CycleLengths.Shorten
