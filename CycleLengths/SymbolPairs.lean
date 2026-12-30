import CycleLengths.MixedCells
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι : Type*} {S A : Finset ι} {X Y : ι → ℕ} {n t : ℕ} {T : Row} {f : ℕ → ℕ}

def flipAt (b : ι → Bool) (X Y : ι → ℕ) (i : ι) := if b i then Y i else X i

structure Matching (S : Finset ι) (X Y : ι → ℕ) (n : ℕ) : Prop where
  fit : ∀ i ∈ S, X i<n ∧ Y i<n
  inj : Set.InjOn X ↑S
  other : Set.InjOn Y ↑S
  avoid : ∀ i ∈ S, ∀ j ∈ S, X i ≠ Y j

theorem Arrows.matching (a : Arrows n T f) : Matching T (location T f) (onHead T f) (2*n) := by
  refine ⟨?_,(loc_mono T f).injective.injOn,head_inj T f,fun _ _ _ h => head_diff h _⟩
  intro i hi
  exact ⟨(loc_mono _ _ (mem_range.mp (a.sub hi))).trans_le a.limit,
    (head_pos hi).2.trans_le (((loc_mono _ _).monotone (a.fit _ hi)).trans a.limit)⟩

lemma Matching.sub (m : Matching S X Y n) (h : A ⊆ S) : Matching A X Y n :=
  ⟨fun _ hi => m.fit _ (h hi),fun _ hi _ hj => m.inj (h hi) (h hj),
    fun _ hi _ hj => m.other (h hi) (h hj),fun _ hi _ hj => m.avoid _ (h hi) _ (h hj)⟩

lemma Matching.symm (m : Matching S X Y n) : Matching S Y X n :=
  ⟨fun _ hi => (m.fit _ hi).symm,m.other,m.inj,fun _ hi _ hj => (m.avoid _ hj _ hi).symm⟩

lemma Matching.inject (m : Matching S X Y n) (b : ι → Bool) : Set.InjOn (flipAt b X Y) ↑S := by
  intro i hi j hj eq
  unfold flipAt at eq
  split at eq <;> split at eq
  · exact m.other hi hj eq
  · exact False.elim (m.avoid _ hj _ hi eq.symm)
  · exact False.elim (m.avoid _ hi _ hj eq)
  exact m.inj hi hj eq

lemma Matching.orient (m : Matching S X Y n) (b : ι → Bool) :
    Matching S (flipAt b X Y) (flipAt b Y X) n := by
  refine ⟨?_,m.inject b,m.symm.inject b,?_⟩
  · intro i hi
    unfold flipAt
    split
    · exact (m.fit _ hi).symm
    exact m.fit _ hi
  intro i hi j hj eq
  unfold flipAt at eq
  split at eq <;> split at eq
  · exact m.avoid _ hj _ hi eq.symm
  · have := m.other hi hj eq
    subst i;contradiction
  · have := m.inj hi hj eq
    subst i;contradiction
  exact m.avoid _ hi _ hj eq

lemma Matching.ordered (m : Matching S X Y n) :
    Matching S (fun i => min (X i) (Y i)) (fun i => max (X i) (Y i)) n := by
  have v := m.orient (fun i => decide (Y i<X i))
  have a : flipAt (fun i => decide (Y i<X i)) X Y = fun i => min (X i) (Y i) := by
    funext i
    simp only [flipAt,decide_eq_true_eq];split <;> omega
  have d : flipAt (fun i => decide (Y i<X i)) Y X = fun i => max (X i) (Y i) := by
    funext i
    simp only [flipAt,decide_eq_true_eq];split <;> omega
  rwa [a,d] at v

def touch (S : Finset ι) (X Y : ι → ℕ) (E : Row) :=
  S.filter fun i => X i ∈ E ∨ Y i ∈ E

theorem Matching.touch_count (m : Matching S X Y n) (E : Row) :
    #(touch S X Y E) ≤ #E := by
  let b := fun i => decide (X i ∉ E)
  have sub : (touch S X Y E).image (flipAt b X Y) ⊆ E := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := (mem_filter.mp hi).2
    simp only [b,flipAt,decide_eq_true_eq]
    split <;> tauto
  have v := card_le_card sub
  rwa [card_image_of_injOn ((m.sub (show touch S X Y E ⊆ S from filter_subset _ _)).inject b)] at v

def disk (r x : ℕ) := Icc (x-r) (x+r)

lemma disk_size (r x : ℕ) : #(disk r x) ≤ 2*r+1 := by
  rw [disk,Nat.card_Icc];omega

lemma disk_mem {r x y : ℕ} : y ∈ disk r x ↔ x ≤ y+r ∧ y ≤ x+r := by
  rw [disk,mem_Icc];omega

def strips (C : Row) (r : ℕ) := C.biUnion (disk r)

lemma strips_count (C : Row) (r : ℕ) : #(strips C r) ≤ #C*(2*r+1) :=
  card_biUnion_le_card_mul _ _ _ (fun i _ => disk_size _ i)

theorem Matching.trim (m : Matching S X Y n) (C : Row) (r : ℕ) :
    #(touch S X Y (strips C r)) ≤ #C*(2*r+1) :=
  (m.touch_count _).trans (strips_count _ _)

theorem far_link (m : Matching S X Y n) (h : 4*t+2 < #S) (u v : ℕ) :
    ∃ i ∈ S, (X i+t<u ∨ u+t<X i) ∧ (Y i+t<v ∨ v+t<Y i) := by
  by_contra! no
  have sub : S ⊆ touch S X Y (strips {u,v} t) := by
    intro i hi
    refine mem_filter.mpr ⟨hi,?_⟩
    by_cases x : X i ∈ disk t u
    · exact Or.inl (mem_biUnion.mpr ⟨u,by simp,x⟩)
    rw [disk_mem] at x
    have := no i hi (by omega)
    exact Or.inr (mem_biUnion.mpr ⟨v,by simp,disk_mem.mpr (by omega)⟩)
  have tot := (card_le_card sub).trans (m.trim _ _)
  have p : #({u,v} : Row) ≤ 2 := (card_insert_le _ _).trans (by simp)
  have z := Nat.mul_le_mul_right (2*t+1) p
  omega
end CycleLengths.Shorten
