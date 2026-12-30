import CycleLengths.SymbolPairs
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι κ : Type*} {S A : Finset ι} {X Y : ι → ℕ} {b r n t : ℕ} {C : ι → κ} {o : Bool}

def Across (S : Finset ι) (X Y : ι → ℕ) (o : Bool) (b : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, X i+b<X j →
    if o then Y i ≤ Y j+b else Y j ≤ Y i+b

lemma Across.sub (h : Across S X Y o b) (a : A ⊆ S) : Across A X Y o b :=
  fun _ hi _ hj => h _ (a hi) _ (a hj)

lemma Across.flip (h : Across S X Y o b) : Across S Y X o b := by
  intro i hi j hj y
  split
  next u =>
    by_contra! z
    have w := h j hj i hi z
    rw [if_pos u] at w
    omega
  next u =>
    by_contra! z
    have w := h i hi j hj z
    rw [if_neg u] at w
    omega

lemma Across.of_zig {a : ℕ} (h : ∀ i ∈ S, ∀ j ∈ S, X i+b ≤ X j → ¬zig b a (Y i) (Y j)) :
    Across S X Y (decide (a%2≠0)) b := by
  intro i hi j hj x
  have p := h i hi j hj x.le
  simp only [decide_eq_true_eq]
  unfold zig at p
  split at p <;> split <;> omega

def lead (o : Bool) (r x y : ℕ) := if o then x+r<y else y+r<x

lemma lead.weaken {x y : ℕ} (h : lead o r x y) (u : t ≤ r) : lead o t x y := by
  unfold lead at *
  cases o <;> simp only [if_true,if_false,Bool.false_eq_true] at * <;> omega

def Divides (S : Finset ι) (X : ι → ℕ) (t : ℕ) :=
  ∃ i ∈ S, ∃ j ∈ S, X i<t ∧ t ≤ X j

lemma outermost (S : Finset ι) (Y : ι → ℕ) (o : Bool) (ne : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, if o then Y j ≤ Y i else Y i ≤ Y j := by
  cases o
  · exact exists_min_image S Y ne
  exact exists_max_image S Y ne

/-- The single extra cut needed on the opposite projection. -/
theorem Across.cleave (h : Across S X Y o b) (t : ℕ) (r : ℕ) :
    ∃ v : ℕ, ∀ i ∈ S, ∀ j ∈ S, X i+b<t → t ≤ X j →
      Y j ∉ disk (b+r) v → lead o r (Y i) (Y j) := by
  classical
  let L := S.filter fun i => X i+b<t
  by_cases ne : L.Nonempty
  · obtain ⟨k,hk,m⟩ := outermost L Y o ne
    refine ⟨Y k,?_⟩
    intro i hi j hj u v z
    have a := m i (mem_filter.mpr ⟨hi,u⟩)
    obtain ⟨w,l⟩ := mem_filter.mp hk
    have q := h k w j hj (l.trans_le v)
    rw [disk_mem] at z
    unfold lead
    cases o <;> simp only [if_true,if_false,Bool.false_eq_true] at * <;> omega
  exact ⟨0,fun i hi _ _ u => False.elim (ne ⟨i,mem_filter.mpr ⟨hi,u⟩⟩)⟩

def SingleAt [DecidableEq κ] (S : Finset ι) (C : ι → κ) (X : ι → ℕ) (D : Row) :=
  ∀ t ∈ D, ∀ i ∈ S, ∀ j ∈ S, Divides (cluster S C i) X t →
    Divides (cluster S C j) X t → C i=C j

def InBoxes [DecidableEq κ] (S : Finset ι) (C : ι → κ) (X Y : ι → ℕ) (O : κ → Bool) (b : ℕ) :=
  ∀ i ∈ S, Across (cluster S C i) X Y (O (C i)) b

def Split (S : Finset ι) (C : ι → κ) (X Y : ι → ℕ) (O : κ → Bool) (D : Row) (r : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, C i=C j → ∀ t ∈ D, X i<t → t ≤ X j → lead (O (C i)) r (Y i) (Y j)

theorem choose_cuts [DecidableEq κ] {O : κ → Bool} {D : Row}
    (w : SingleAt S C X D) (a : InBoxes S C X Y O b) (r : ℕ) :
    ∃ E : Row, #E ≤ #D ∧ ∀ t ∈ D, ∀ i ∈ S, ∀ j ∈ S, C i=C j →
       X i+b<t → t ≤ X j → Y j ∉ strips E (b+r) → lead (O (C i)) r (Y i) (Y j) := by
  classical
  have one (t) : ∃ v : ℕ, t ∈ D → ∀ i ∈ S, ∀ j ∈ S, C i=C j →
      X i+b<t → t ≤ X j → Y j ∉ disk (b+r) v → lead (O (C i)) r (Y i) (Y j) := by
    by_cases u : ∃ k ∈ S, Divides (cluster S C k) X t
    · obtain ⟨k,hk,m⟩ := u
      obtain ⟨v,l⟩ := (a _ hk).cleave t r
      refine ⟨v,?_⟩
      intro ht i hi j hj eq x y
      have d : Divides (cluster S C i) X t := ⟨i,mem_filter.mpr ⟨hi,rfl⟩,j,
        mem_filter.mpr ⟨hj,eq.symm⟩,by omega,y⟩
      have e := w _ ht i hi k hk d m
      rw [e]
      exact l _ (mem_filter.mpr ⟨hi,e⟩) _ (mem_filter.mpr ⟨hj,eq.symm.trans e⟩) x y
    refine ⟨0,?_⟩
    intro _ i hi j hj eq x y
    exact False.elim (u ⟨i,hi,i,mem_filter.mpr ⟨hi,rfl⟩,j,mem_filter.mpr ⟨hj,eq.symm⟩,by omega,y⟩)
  choose g spec using one
  refine ⟨D.image g,card_image_le,?_⟩
  intro t ht i hi j hj eq x y z
  exact spec t ht i hi j hj eq x y (fun m => z (mem_biUnion.mpr ⟨_,mem_image_of_mem _ ht,m⟩))
end CycleLengths.Shorten
