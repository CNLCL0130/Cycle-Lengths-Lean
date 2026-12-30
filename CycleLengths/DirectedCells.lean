import CycleLengths.GridCuts
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι : Type*} {S A : Finset ι} {X Y : ι → ℕ} {C D : Row} {n u : ℕ}
  {i j : ι × Bool}

def startCell (X Y : ι → ℕ) (D : Row) (i : ι × Bool) := level D (endpoint X Y i)
def endCell (X Y : ι → ℕ) (D : Row) (i : ι × Bool) := startCell X Y D (opposite i)

def modelPairs (S : Finset ι) (X Y : ι → ℕ) (C D : Row) (i j : ι × Bool) :=
  pairsAt (directions S) (startCell X Y C) (endCell X Y C) (startCell X Y D)
    (startCell X Y C i,endCell X Y C i,endCell X Y C j)

def Pivot (S : Finset ι) (X Y : ι → ℕ) (C D : Row) (i j : ι × Bool) :=
  Middle (· ∈ modelPairs S X Y C D i j) (startCell X Y D) (endCell X Y D) (i,j)

lemma Middle.weaken {P Q : ι × ι → Prop} {w : ι × ι} (h : Middle P X Y w)
    (sub : ∀ p, P p → Q p) : Middle Q X Y w := by
  obtain ⟨m,o,a,b,c,d,e,f,g,k,l⟩ := h
  exact ⟨sub _ m,o,a,b,c,d,sub _ e,sub _ f,sub _ g,sub _ k,l⟩

lemma directions_sub (s : A ⊆ S) : directions A ⊆ directions S :=
  fun _ h => mem_product.mpr ⟨s (mem_product.mp h).1,(mem_product.mp h).2⟩

lemma Pivot.grow (h : Pivot A X Y C D i j) (s : A ⊆ S) : Pivot S X Y C D i j := by
  apply Middle.weaken h
  intro p hp
  obtain ⟨m,g⟩ := mem_filter.mp hp
  obtain ⟨a,b⟩ := mem_product.mp m
  exact mem_filter.mpr ⟨mem_product.mpr ⟨directions_sub s a,directions_sub s b⟩,g⟩

lemma endpoint_fit (m : Matching S X Y n) (h : i ∈ directions S) : endpoint X Y i<n := by
  have v := m.fit _ (mem_product.mp h).1
  unfold endpoint;split <;> tauto

lemma opposite_in (h : i ∈ directions S) : opposite i ∈ directions S :=
  direction (mem_product.mp h).1 _

def Finer (n : ℕ) (C D : Row) := ∀ x<n, ∀ y<n, level D x=level D y → level C x=level C y

lemma Finer.step (f : Finer n C D) (m : Matching S X Y n)
    (hi : i ∈ directions S) (hj : j ∈ directions S)
    (e : startCell X Y D i=startCell X Y D j) :
    startCell X Y C i=startCell X Y C j :=
  f _ (endpoint_fit m hi) _ (endpoint_fit m hj) e

def cellCost (C : Row) (u : ℕ) := (#C+1)^3*(3*4^4)*u

theorem clear_mixed [DecidableEq ι] (m : Matching S X Y n)
    (f : Finer n C D) (h : Narrow n D u) :
    ∃ A ⊆ S, #(S \ A) ≤ cellCost C u ∧ ∀ i ∈ directions A, ∀ j ∈ directions A,
      startCell X Y D i=startCell X Y D j → Pivot S X Y C D i j := by
  let K := range (#C+1)
  have fit (i) (_ : i ∈ directions S) :
      startCell X Y C i ∈ K ∧ endCell X Y C i ∈ K :=
    ⟨mem_range.mpr (Nat.lt_succ_of_le (level_le _ _)),mem_range.mpr (Nat.lt_succ_of_le (level_le _ _))⟩
  obtain ⟨E,b,w⟩ := mixed_cells _ _ _ (startCell X Y D) (endCell X Y D) fit
  obtain ⟨A,s,k,g⟩ := m.clear_cells h E
  have good (i) (hi : i ∈ directions A) : startCell X Y D i ∉ E := by
    have z := g _ (mem_product.mp hi).1
    unfold startCell endpoint;split <;> tauto
  refine ⟨A,s,k.trans (Nat.mul_le_mul_right _ ?_),?_⟩
  · simpa only [K,card_range] using b
  intro i hi j hj e
  have p := directions_sub s hi
  have q := directions_sub s hj
  exact w _ p _ q (f.step m p q e) e (good _ hi) (good _ (opposite_in hi)) (good _ (opposite_in hj))

theorem make_dedicated [DecidableEq ι] (m : Matching S X Y n)
    (f : Finer n C D) (h : Narrow n D u)
    (long : ∀ i ∈ S, level C (X i)<level C (Y i))
    (no : ∀ i j, Pivot S X Y C D i j → endCell X Y C i=endCell X Y C j) :
    ∃ A ⊆ S, #(S \ A) ≤ cellCost C u ∧ Dedicated A (targets X Y (level C)) X Y D := by
  obtain ⟨A,s,c,w⟩ := clear_mixed m f h
  refine ⟨A,s,c,dedicated ?_ ?_ (fun _ hi => long _ (s hi)) ?_⟩
  · exact fun _ hi _ hj e => f.step (m.sub s) hi hj e
  · exact fun _ hi _ hj e => no _ _ (w _ hi _ hj e)
  intro i hi
  exact le_of_not_gt fun lt => not_le.mpr (long _ (s hi)) (level_mono C lt.le)
end CycleLengths.Shorten
