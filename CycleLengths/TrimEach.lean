import CycleLengths.SquareBounds
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι κ : Type*} {S A : Finset ι} {X Y : ι → ℕ}
  {b r n : ℕ} {C : ι → κ} {O : κ → Bool} {D F : Row}

lemma InBoxes.sub [DecidableEq κ] (h : InBoxes S C X Y O b) (s : A ⊆ S) : InBoxes A C X Y O b :=
  fun _ hi => (h _ (s hi)).sub fun _ m => mem_filter.mpr
    ⟨s (mem_filter.mp m).1,(mem_filter.mp m).2⟩

lemma Split.sub (h : Split S C X Y O D r) (s : A ⊆ S) (d : F ⊆ D) : Split A C X Y O F r :=
  fun _ hi _ hj e _ ht => h _ (s hi) _ (s hj) e _ (d ht)

lemma margins.sub (h : margins S X Y D r) (s : A ⊆ S) (d : F ⊆ D) : margins A X Y F r := by
  have sub : strips F r ⊆ strips D r := by
    intro i hi
    obtain ⟨j,hj,m⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨j,d hj,m⟩
  exact fun _ hi => ⟨fun e => (h _ (s hi)).1 (sub e),fun e => (h _ (s hi)).2 (sub e)⟩

lemma cluster_same [DecidableEq κ] {i : ι} (h : i ∈ S) : i ∈ cluster S C i := mem_filter.mpr ⟨h,rfl⟩

lemma single_part [DecidableEq κ] (S : Finset ι) (C : ι → κ) (c : κ) (X D) :
    SingleAt (part S C c) C X D :=
  fun _ _ _ hi _ hj _ _ => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm

theorem trim_each [DecidableEq κ] [DecidableEq ι] (m : Matching S X Y n)
    (h : InBoxes S C X Y O b) (D : Row) (r : ℕ) :
    ∃ A ⊆ S, #(S \ A) ≤ #(S.image C)*(3*#D*(2*(b+r)+1)) ∧
      margins A X Y D (b+r) ∧ Split A C X Y O D r ∧ Split A C Y X O D r := by
  classical
  have step (c) := thin (m.sub (show part S C c ⊆ S from filter_subset _ _))
    (single_part S C c X D) (single_part S C c Y D) (h.sub (filter_subset _ _)) r
  choose B sub pay away x y using step
  let E := (S.image C).biUnion (fun c => part S C c \ B c)
  let A := S \ E
  have fit : A ⊆ S := sdiff_subset
  have good (i) (hi : i ∈ A) : i ∈ B (C i) := by
    by_contra no
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr
      ⟨_,mem_image_of_mem C (fit hi),mem_sdiff.mpr ⟨cluster_same (fit hi),no⟩⟩)
  refine ⟨A,fit,?_,fun _ hi => away _ _ (good _ hi),?_,?_⟩
  · have sm : S \ A ⊆ E := by intro i hi;simp only [A,mem_sdiff] at hi;tauto
    exact (card_le_card sm).trans (card_biUnion_le_card_mul _ _ _ fun c _ => pay c)
  · intro i hi j hj e
    exact x _ _ (good i hi) _ (e.symm ▸ good j hj) e
  intro i hi j hj e
  exact y _ _ (good i hi) _ (e.symm ▸ good j hj) e

lemma square_status {i j : ι} (h : square C X Y D i=square C X Y D j) :
    C i=C j ∧ level D (X i)=level D (X j) ∧ level D (Y i)=level D (Y j) := by
  simpa only [square,Prod.mk.injEq] using h

lemma Split.inherit (h : Split S C X Y O D r) (F : Row) :
    Split S (square C X Y F) X Y (fun p => O p.1) D r :=
  fun _ hi _ hj eq => h _ hi _ hj (square_status eq).1

lemma separate_clusters {i j : ι} (h : Separated S C X Y O D r)
    (hi : i ∈ S) (hj : j ∈ S) (eq : C i=C j)
    (ne : square C X Y D i ≠ square C X Y D j)
    (w : X i ≤ X j) :
    X i+r<X j ∧ lead (O (C i)) r (Y i) (Y j) ∧
      leftSquare (O (C i)) (square C X Y D i) (square C X Y D j) := by
  rcases square_cases eq ne (O (C i)) with l|l
  · exact ⟨(h _ hi _ hj eq l).1,(h _ hi _ hj eq l).2,l⟩
  rw [eq] at l
  have z := (h _ hj _ hi eq.symm l).1
  omega
end CycleLengths.Shorten
