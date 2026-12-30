import CycleLengths.Laminar
namespace CycleLengths.Arrangement
open Finset SimpleGraph Mesh Segment
variable {ι κ V : Type*} {G : SimpleGraph V} {n h : ℕ} {P : Segment G n} {K : Row}
    {Y Z : Slice n} {I J : Finset (Slice n)} {i : ι} {D : ι → Duo n} {tag : ι → κ} {F E : Finset ι}

def Away (x : Slice n) (d : Duo n) :=
  x.hi<d.L.lo ∨ (d.L.hi<x.lo ∧ x.hi<d.R.lo) ∨ d.R.hi<x.lo

structure Panel (P : Segment G n) (K : Row) (h : ℕ) (F : Finset ι) (D : ι → Duo n)
    (tag : ι → κ) (Y : Slice n) (I : Finset (Slice n)) : Prop where
  pairs : Laminar F D tag
  live : ∀ i ∈ F, P.Live (D i) K h
  fit : ∀ i ∈ F, Y.lo ≤ (D i).L.lo ∧ (D i).R.hi ≤ Y.hi
  gap : FitsGap I Y.lo Y.hi
  apart : ∀ i ∈ F, ∀ x ∈ I, Away x (D i)

lemma Panel.sub (t : Panel P K h F D tag Y I) (e : E ⊆ F) (j : J ⊆ I)
    (fit : ∀ i ∈ E, Z.lo ≤ (D i).L.lo ∧ (D i).R.hi ≤ Z.hi)
    (gap : FitsGap J Z.lo Z.hi) : Panel P K h E D tag Z J :=
  ⟨t.pairs.sub e,fun _ a => t.live _ (e a),fit,gap,fun _ a _ b => t.apart _ (e a) _ (j b)⟩

lemma Panel.peel [DecidableEq ι] (t : Panel P K h F D tag Y I) (out : Outer F D i) :
    ∃ A B J, Flank Y (D i).outer I A B J ∧ Panel P K h (F.erase i) D tag (D i).inner J := by
  let A := I.filter fun x => x.hi < (D i).L.lo
  let B := I.filter fun x => (D i).R.hi < x.lo
  let J := I \ (A ∪ B)
  have z := t.fit _ out.1
  have s : J ⊆ I := sdiff_subset
  have u : A ∪ B ⊆ I := union_subset (filter_subset _ _) (filter_subset _ _)
  refine ⟨A,B,J,⟨⟨z.1,?_⟩,⟨z.2,?_⟩,?_,disjoint_sdiff_self_right,
    (union_sdiff_of_subset u).symm⟩,t.sub (erase_subset _ _) s ?_ ⟨(D i).gap.le,?_⟩⟩
  · intro x hx
    obtain ⟨m,v⟩ := mem_filter.mp hx
    exact ⟨(t.gap.2 _ m).1,v.le⟩
  · intro x hx
    obtain ⟨m,v⟩ := mem_filter.mp hx
    exact ⟨v.le,(t.gap.2 _ m).2⟩
  · apply disjoint_left.mpr
    intro x a b
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    have := Duo_left (D i)
    have := x.order
    omega
  · intro j hj
    obtain ⟨a,b⟩ := mem_erase.mp hj
    exact ⟨(out.2 j b a).1.le,(out.2 j b a).2.le⟩
  intro x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  rcases t.apart _ out.1 _ a with l|⟨p,q⟩|r
  · exact False.elim (b (mem_union_left _ (mem_filter.mpr ⟨a,l⟩)))
  · exact ⟨p.le,q.le⟩
  exact False.elim (b (mem_union_right _ (mem_filter.mpr ⟨a,r⟩)))

variable [DecidableEq κ]

def Parsed (P : Segment G n) (K : Row) (h : ℕ) (F : Finset ι) (D : ι → Duo n)
    (tag : ι → κ) (Y : Slice n) (I : Finset (Slice n)) :=
  P.Layout K h Y I (∑ i ∈ F, (D i).count K) #F #(F.image tag) ∧
  ∀ i, Outer F D i → Padded P K h Y I (D i) (∑ i ∈ F, (D i).count K) #F #(F.image tag)

lemma Panel.wrap [DecidableEq ι] (t : Panel P K h F D tag Y I) (out : Outer F D i)
    (ih : ∀ J, Panel P K h (F.erase i) D tag (D i).inner J →
      Parsed P K h (F.erase i) D tag (D i).inner J) :
    Parsed P K h F D tag Y I := by
  obtain ⟨A,B,J,x,z⟩ := t.peel out
  obtain ⟨p,q⟩ := ih _ z
  have v := t.live _ out.1
  have built : Wrapped P K h (D i).outer J (∑ j ∈ F, (D j).count K) #F #(F.image tag) := by
    have sum := add_sum_erase F (fun j => (D j).count K) out.1
    have eq : F.image tag=insert (tag i) ((F.erase i).image tag) := by
      rw [← image_insert,insert_erase out.1]
    rw [← sum,← card_erase_add_one out.1,eq]
    by_cases m : tag i ∈ (F.erase i).image tag
    · rw [insert_eq_of_mem m]
      obtain ⟨k,outer⟩ := t.pairs.next out m
      obtain ⟨ne,mem⟩ := mem_erase.mp outer.1
      exact (q _ outer).add (out.2 _ mem ne) v
    rw [card_insert_of_not_mem m]
    exact Wrapped.beginGroup p v
  have m : Padded P K h Y I (D i) (∑ j ∈ F, (D j).count K) #F #(F.image tag) := ⟨A,B,J,x,built⟩
  exact ⟨m.finish,fun j hj => by rw [hj.unique out];exact m⟩
end CycleLengths.Arrangement
