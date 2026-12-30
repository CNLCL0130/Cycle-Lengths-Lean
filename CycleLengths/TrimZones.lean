import CycleLengths.ApplySurvey
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {P R : Row} {big : ℕ → Row} {dest₀ : ℕ → ℕ} {dense : ℕ → Prop}

variable {K E : ℚ}
open scoped Classical
variable {G : Row} {C N Q : ℕ}
variable {O : Row} {Z₀ Q₁ : ℕ}


def buff (M : Row) (r : ℕ) (X : Row) := X.filter fun i => i+r ∈ X ∧ Disjoint X M
abbrev patches (n t : ℕ) (M : Row) (r a : ℕ) := buff M r (tileAt n t a)

lemma buff_sub (M r X) : buff M r X ⊆ X := filter_subset _ _

lemma buff_nested (sub : X ⊆ Y) (d : Disjoint Y M) (r) : buff M r X ⊆ buff M r Y :=
  fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,sub (mem_filter.mp h).2.1,d⟩

lemma buff_patch (p : Solid X) (l : 4*#X ≤ m) (M r) : Patch M m (buff M r X) := by
  refine ⟨?_,(Nat.mul_le_mul_left _ (card_le_card (buff_sub M r X))).trans l,?_⟩
  · intro x hx y hy i hi
    obtain ⟨a,b,c⟩ := mem_filter.mp hx
    obtain ⟨d,e,_⟩ := mem_filter.mp hy
    rw [mem_Icc] at hi
    exact mem_filter.mpr ⟨p _ a _ d (mem_Icc.mpr hi),p _ b _ e (mem_Icc.mpr (by omega)),c⟩
  exact disjoint_left.mpr fun _ h => disjoint_left.mp (mem_filter.mp h).2.2 (mem_filter.mp h).1

lemma buff_clear (p : Solid X) (d : Disjoint X M) (r) : #(X \ buff M r X) ≤ r := by
  refine (card_le_card ?_).trans (p.margin r)
  intro i h
  obtain ⟨x,y⟩ := mem_sdiff.mp h
  exact mem_filter.mpr ⟨x,fun k => y (mem_filter.mpr ⟨x,k,d⟩)⟩

lemma tile_convex (p : 0<t) (n a) : Solid (tileAt n t a) := by
  by_cases h : (tileAt n t a).Nonempty
  · obtain ⟨i,m⟩ := h
    obtain ⟨l,rfl⟩ := mem_filter.mp m
    exact tile_solid (Nat.zero_lt_of_lt (mem_range.mp l)) p (label_bound p (mem_range.mp l))
  simp [Solid,not_nonempty_iff_eq_empty.mp h]

lemma tile_patch (p : 0<t) (l : 4*unitWidth n t ≤ m) (M r a) :
    Patch M m (patches n t M r a) :=
  buff_patch (tile_convex p _ _) ((Nat.mul_le_mul_left _ (tile_small p _ _)).trans l) M r

lemma tile_remote (p : 0<t) (n M r) (a c) (d : a ≠ c) :
    remote r (patches n t M r a) (patches n t M r c) := by
  have l : Disjoint (tileAt n t a) (tileAt n t c) :=
    disjoint_left.mpr fun _ h k => d ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  rcases Arrangement.solid_order (tile_convex p _ _) (tile_convex p _ _) l with x|x
  · exact .inl fun _ h _ k => x _ (mem_filter.mp h).2.1 _ (mem_filter.mp k).1
  exact .inr fun _ h _ k => x _ (mem_filter.mp h).2.1 _ (mem_filter.mp k).1

lemma own_tile (t) (i : x<n) : x ∈ tileAt n t (label n t x) :=
  mem_filter.mpr ⟨mem_range.mpr i,rfl⟩

lemma sub_tile (p : 0<t) (l : N ∣ t) (n x) :
    tileAt n t (label n t x) ⊆ tileAt n N (label n N x) := by
  obtain ⟨b,rfl⟩ := l
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,
    nested _ _ _ (Nat.pos_of_mul_pos_left p) _ _ (mem_filter.mp h).2⟩

def tileMargins (n t r : ℕ) := (range t).biUnion fun a => endZone (tileAt n t a) r
def markedTiles (n t : ℕ) (M : Row) := (M.image (label n t)).biUnion (tileAt n t)

lemma tileMargins_size (p : 0<t) (n r) : #(tileMargins n t r) ≤ t*r := by
  have k := card_biUnion_le_card_mul (range t) (fun a => endZone (tileAt n t a) r)
    r (fun a _ => (tile_convex p n a).margin _)
  rwa [card_range] at k

lemma markedTiles_size (p : 0<t) (n M) : #(markedTiles n t M) ≤ #M*unitWidth n t :=
  (card_biUnion_le_card_mul _ _ _ (fun _ _ => tile_small p _ _)).trans
    (Nat.mul_le_mul_right _ card_image_le)

lemma away_edge (p : 0<t) (i : x<n) (l : x ∉ tileMargins n t r) :
    x+r ∈ tileAt n t (label n t x) :=
  of_not_not fun e => l (mem_biUnion.mpr ⟨_,mem_range.mpr (label_bound p i),
    mem_filter.mpr ⟨own_tile t i,e⟩⟩)

lemma unmarked (i : x<n) (l : x ∉ markedTiles n t M) : Disjoint (tileAt n t (label n t x)) M := by
  apply disjoint_left.mpr
  intro y hy m
  exact l (mem_biUnion.mpr ⟨_,mem_image_of_mem _ m,by rw [(mem_filter.mp hy).2];exact own_tile t i⟩)
end CycleLengths.Shorten
