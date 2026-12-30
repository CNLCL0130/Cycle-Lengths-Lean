import CycleLengths.Wrapped
namespace CycleLengths.Arrangement
open Finset SimpleGraph Mesh Segment
variable {ι κ : Type*} {n : ℕ} {F E : Finset ι} {D : ι → Duo n} {tag : ι → κ}
    {i j k : ι} {X Y : Duo n}

lemma Duo_left (X : Duo n) : X.L.lo<X.R.hi := (X.L.order.trans_lt X.gap).trans_le X.R.order

lemma Around.lt (p : Around X Y) : X.L.lo<Y.L.lo := X.L.order.trans_lt p.1

lemma Around.trans {Z : Duo n} (p : Around X Y) (q : Around Y Z) : Around X Z :=
  ⟨p.1.trans q.lt,(q.2.trans_le Y.R.order).trans p.2⟩

lemma BeforePair.lt (p : BeforePair X Y) : X.L.lo<Y.L.lo := (Duo_left X).trans p

lemma BeforePair.near (p : BeforePair X Y) : ¬ Around X Y := by
  intro h
  exact (lt_irrefl _) (((p.trans (Duo_left Y)).trans h.2).trans_le X.R.order)

def Outer (F : Finset ι) (D : ι → Duo n) (i : ι) :=
  i ∈ F ∧ ∀ j ∈ F, j ≠ i → Around (D i) (D j)

lemma Outer.unique (a : Outer F D i) (b : Outer F D j) : i=j := by
  by_contra e
  exact (not_lt_of_ge (b.2 _ a.1 e).lt.le) (a.2 _ b.1 (Ne.symm e)).lt

structure Laminar (F : Finset ι) (D : ι → Duo n) (tag : ι → κ) : Prop where
  ordered : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
    BeforePair (D i) (D j) ∨ BeforePair (D j) (D i) ∨ Around (D i) (D j) ∨ Around (D j) (D i)
  diff : ∀ i ∈ F, ∀ j ∈ F, BeforePair (D i) (D j) → tag i ≠ tag j
  close : ∀ i ∈ F, ∀ k ∈ F, ∀ j ∈ F, tag i=tag k → tag i ≠ tag j →
    Around (D i) (D k) → Around (D i) (D j) → Around (D k) (D j)

lemma Laminar.sub (v : Laminar F D tag) (u : E ⊆ F) : Laminar E D tag :=
  ⟨fun _ hi _ hj => v.ordered _ (u hi) _ (u hj),fun _ hi _ hj => v.diff _ (u hi) _ (u hj),
    fun _ hi _ hk _ hj => v.close _ (u hi) _ (u hk) _ (u hj)⟩

lemma Laminar.first (v : Laminar F D tag) (hi : i ∈ F) (hj : j ∈ F) (ne : j ≠ i)
    (h : (D i).L.lo ≤ (D j).L.lo) : BeforePair (D i) (D j) ∨ Around (D i) (D j) := by
  rcases v.ordered i hi j hj ne.symm with a|b|c|d
  · exact .inl a
  · exact False.elim (not_lt_of_ge h b.lt)
  · exact .inr c
  exact False.elim (not_lt_of_ge h d.lt)

lemma Laminar.next [DecidableEq ι] [DecidableEq κ] (v : Laminar F D tag) (out : Outer F D i)
    (more : tag i ∈ (F.erase i).image tag) : ∃ k, Outer (F.erase i) D k := by
  let S := (F.erase i).filter fun j => tag i=tag j
  obtain ⟨j,hj,e⟩ := mem_image.mp more
  obtain ⟨k,hk,min⟩ := exists_min_image S (fun a => (D a).L.lo)
    ⟨j,mem_filter.mpr ⟨hj,e.symm⟩⟩
  obtain ⟨m,z⟩ := mem_filter.mp hk
  obtain ⟨p,a⟩ := mem_erase.mp m
  refine ⟨k,m,?_⟩
  intro l hl ne
  obtain ⟨q,b⟩ := mem_erase.mp hl
  by_cases u : tag i=tag l
  · have h := v.first a b ne (min l (mem_filter.mpr ⟨hl,u⟩))
    exact h.resolve_left fun t => v.diff _ a _ b t (z.symm.trans u)
  exact v.close _ out.1 _ a _ b z u (out.2 _ a p) (out.2 _ b q)

lemma Laminar.split (v : Laminar F D tag) (ne : F.Nonempty) (no : ¬∃ i, Outer F D i) :
    ∃ i ∈ F, (∃ j ∈ F, BeforePair (D i) (D j)) ∧
      ∀ j ∈ F, (D j).R.hi ≤ (D i).R.hi ∨ BeforePair (D i) (D j) := by
  obtain ⟨i,hi,l⟩ := exists_min_image F (fun a => (D a).L.lo) ne
  refine ⟨i,hi,?_,?_⟩
  · by_contra! bad
    exact no ⟨i,hi,fun j hj h => (v.first hi hj h (l j hj)).resolve_left (bad j hj)⟩
  intro j hj
  by_cases e : j=i
  · exact .inl (e ▸ le_rfl)
  exact (v.first hi hj e (l j hj)).symm.imp_left (fun p => p.2.le.trans (D i).R.order)
end CycleLengths.Arrangement
