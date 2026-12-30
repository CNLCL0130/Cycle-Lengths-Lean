import CycleLengths.Sharp

open Finset SimpleGraph
namespace CycleLengths
variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- An idempotent map onto centres. Non-fixed points are leaves.
The last condition rules out isolated vertices. -/
structure Stars (n : ℕ) (E : ℕ → ℕ → Prop) where
  f : ℕ → ℕ
  bound : ∀ x < n, f x < n
  idem : ∀ x < n, f (f x) = f x
  adj : ∀ x < n, f x ≠ x → E x (f x)
  leaf : ∀ x < n, f x = x → ∃ y < n, y ≠ x ∧ f y = x

namespace Stars
abbrev Pair := ℕ × ℕ
def ends (e : Pair) : Finset ℕ := {e.1,e.2}
def alone (S : Finset Pair) (e : Pair) (x : ℕ) :=
  ∀ a ∈ S, x ∈ ends a → a=e

lemma minimal (A : Finset Pair) (cv : range n ⊆ A.biUnion ends) :
    ∃ S ⊆ A, range n ⊆ S.biUnion ends ∧
      ∀ e ∈ S, alone S e e.1 ∨ alone S e e.2 := by
  classical
  let D := A.powerset.filter (fun U => range n ⊆ U.biUnion ends)
  obtain ⟨S,hs,hm⟩ := exists_min_image D card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),cv⟩⟩
  obtain ⟨ss,cover⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp ss
  refine ⟨S,sub,cover,?_⟩
  intro e he
  have gap : ¬ range n ⊆ (S.erase e).biUnion ends := by
    intro h
    exact not_le_of_gt (card_lt_card (erase_ssubset he)) (hm _
      (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) sub),h⟩))
  obtain ⟨x,hx,no⟩ := not_subset.mp gap
  have only : alone S e x := by
    intro a ha hm
    by_contra bad
    exact no (mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨bad,ha⟩,hm⟩)
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp (cover hx)
  rw [only a ha hx] at hx
  simp only [ends,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact .inl only
  · exact .inr only

theorem ofCover (E : ℕ → ℕ → Prop) (sym : Symmetric E) (A : Finset Pair)
    (cv : range n ⊆ A.biUnion ends)
    (good : ∀ e ∈ A, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ E e.1 e.2) :
    Nonempty (Stars n E) := by
  classical
  obtain ⟨S,s,h,u⟩ := minimal A cv
  let c := fun e : Pair => if alone S e e.1 then e.2 else e.1
  have root (e : Pair) (he : e ∈ S) :
      c e < n ∧ c e ∈ ends e ∧ ∃ y < n, y ∈ ends e ∧ y ≠ c e := by
    obtain ⟨a,b,d,_⟩ := good e (s he)
    unfold c
    split
    · exact ⟨b,by simp [ends],e.1,a,by simp [ends],d⟩
    exact ⟨a,by simp [ends],e.2,b,by simp [ends],d.symm⟩
  have side (e : Pair) (he : e ∈ S) (x) (hx : x ∈ ends e) (ne : x ≠ c e) :
      alone S e x ∧ E x (c e) := by
    have edge := (good e (s he)).2.2.2
    simp only [ends,mem_insert,mem_singleton] at hx
    unfold c at ne ⊢
    split_ifs at ne ⊢ with o
    · rw [hx.resolve_right ne]
      exact ⟨o,edge⟩
    rw [hx.resolve_left ne]
    exact ⟨(u e he).resolve_left o,sym edge⟩
  have same (a : Pair) (ha : a ∈ S) (e : Pair) (he : e ∈ S)
      (x) (hx : x ∈ ends a) (hy : x ∈ ends e) : c a = c e := by
    by_cases l : x = c a
    · by_cases r : x = c e
      · exact l.symm.trans r
      rw [(side e he x hy r).1 a ha hx]
    rw [(side a ha x hx l).1 e he hy]
  have exists_f (x : ℕ) : ∃ z, ∀ e ∈ S, x ∈ ends e → z=c e := by
    by_cases hx : x ∈ S.biUnion ends
    · obtain ⟨a,ha,k⟩ := mem_biUnion.mp hx
      exact ⟨c a,fun e he t => same a ha e he x k t⟩
    exact ⟨x,fun e he t => (hx (mem_biUnion.mpr ⟨e,he,t⟩)).elim⟩
  choose f hf using exists_f
  refine ⟨⟨f,?_,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨a,ha,t⟩ := mem_biUnion.mp (h (mem_range.mpr hx))
    rw [hf x a ha t]
    exact (root a ha).1
  · intro x hx
    obtain ⟨a,ha,t⟩ := mem_biUnion.mp (h (mem_range.mpr hx))
    rw [hf x a ha t]
    exact hf _ a ha (root a ha).2.1
  · intro x hx ne
    obtain ⟨a,ha,t⟩ := mem_biUnion.mp (h (mem_range.mpr hx))
    rw [hf x a ha t] at ne ⊢
    exact (side a ha x t ne.symm).2
  intro x hx he
  obtain ⟨a,ha,t⟩ := mem_biUnion.mp (h (mem_range.mpr hx))
  obtain ⟨y,hy,hm,ne⟩ := (root a ha).2.2
  rw [hf x a ha t] at he
  exact ⟨y,hy,he ▸ ne,(hf _ a ha hm).trans he⟩

variable {E : ℕ → ℕ → Prop} (F : Stars n E)
def size (i : ℕ) := #((range n).filter fun x => F.f x = i)
def centres := (range n).filter (fun i => F.f i = i)
lemma mass : ∑ i ∈ F.centres, F.size i = n := by
  have maps : ∀ i ∈ range n, F.f i ∈ F.centres :=
    fun i hi => mem_filter.mpr ⟨mem_range.mpr (F.bound _ (mem_range.mp hi)), F.idem _ (mem_range.mp hi)⟩
  have sum := sum_fiberwise_of_maps_to maps (fun _ => (1:ℕ))
  simpa [size] using sum
end Stars

namespace RingOrder
variable (C : RingOrder G n)
def IsChord (i j : ℕ) := G.Adj (C.v i) (C.v j) ∧
    (i+1 < j ∧ j+1 < n+i ∨ j+1 < i ∧ i+1 < n+j)

def Forest := Stars n C.IsChord

lemma forest [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (order : Fintype.card V = n) (deg : 3 ≤ G.minDegree) : Nonempty C.Forest := by
  classical
  let A := ((range n) ×ˢ (range n)).filter (fun e => C.IsChord e.1 e.2)
  have sym : Symmetric C.IsChord := fun i j h => ⟨h.1.symm,h.2.symm⟩
  apply Stars.ofCover _ sym A
  · intro x hx
    obtain ⟨p,hp,j,hj,half,ch,ends⟩ := C.incident order deg (mem_range.mp hx)
    have rel : C.IsChord p (rot n p j) := by
      refine ⟨ch,?_⟩
      unfold rot
      by_cases g : p+j<n
      · rw [Nat.mod_eq_of_lt g];omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    refine mem_biUnion.mpr ⟨(p,rot n p j),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr hp,mem_range.mpr (Nat.mod_lt _ (by omega : 0<n))⟩,rel⟩,?_⟩
    simpa only [Stars.ends,mem_insert,mem_singleton] using ends
  intro e he
  obtain ⟨a,b⟩ := mem_filter.mp he
  obtain ⟨i,j⟩ := mem_product.mp a
  exact ⟨mem_range.mp i,mem_range.mp j,fun h => b.1.ne (congrArg C.v h),b⟩
end RingOrder
end CycleLengths
