import CycleLengths.Panels
namespace CycleLengths.Arrangement
open Finset SimpleGraph Mesh Segment
variable {ι κ V : Type*} [DecidableEq ι] [DecidableEq κ] {G : SimpleGraph V}
    {n h : ℕ} {P : Segment G n} {K : Row}
    {Y Z : Slice n} {I J : Finset (Slice n)} {i : ι} {D : ι → Duo n} {tag : ι → κ} {F E : Finset ι}

lemma Panel.divide (t : Panel P K h F D tag Y I) (ne : F.Nonempty) (no : ¬ ∃ i, Outer F D i)
    (ih : ∀ E, E ⊂ F → ∀ Z J, Panel P K h E D tag Z J → Parsed P K h E D tag Z J) :
    Parsed P K h F D tag Y I := by
  obtain ⟨i,hi,⟨j,hj,p⟩,line⟩ := t.pairs.split ne no
  let a := (D i).R.hi
  let U := F.filter fun k => (D k).R.hi ≤ a
  let W := F \ U
  have su : U ⊆ F := filter_subset _ _
  have sw : W ⊆ F := sdiff_subset
  have a₁ : Y.lo ≤ a := (t.fit i hi).1.trans (Duo_left _).le
  have a₂ : a ≤ Y.hi := (t.fit i hi).2
  let L : Slice n := ⟨Y.lo,a,a₁,a₂.trans Y.bound⟩
  let R : Slice n := ⟨a,Y.hi,a₂,Y.bound⟩
  let A := I.filter fun x => x.hi ≤ a
  let B := I \ A
  have sa : A ⊆ I := filter_subset _ _
  have sb : B ⊆ I := sdiff_subset
  have small : U ⊂ F := filter_ssubset.mpr ⟨j,hj,not_le.mpr (lt_trans p (Duo_left _))⟩
  have last : W ⊂ F := sdiff_ssubset su ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩
  have right (k) (hk : k ∈ W) : a < (D k).L.lo :=
    (line k (sw hk)).resolve_left (fun h => (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨sw hk,h⟩))
  have uniq : Disjoint (U.image tag) (W.image tag) := by
    apply disjoint_left.mpr
    intro y u w
    obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    obtain ⟨y,hy,e⟩ := mem_image.mp w
    exact t.pairs.diff _ (su hx) _ (sw hy) (lt_of_le_of_lt (mem_filter.mp hx).2 (right _ hy)) e.symm
  have left := (ih U small L A (t.sub su sa
    (fun _ v => ⟨(t.fit _ (su v)).1,(mem_filter.mp v).2⟩)
    ⟨a₁,fun _ e => ⟨(t.gap.2 _ (sa e)).1,(mem_filter.mp e).2⟩⟩)).1
  have v : FitsGap B a Y.hi := by
    refine ⟨a₂,?_⟩
    intro x hx
    have l : a < x.hi := lt_of_not_ge (fun e => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨sb hx,e⟩))
    have d := Duo_left (D i)
    have r := (D i).R.order
    have e := t.apart i hi x (sb hx)
    change (D i).R.hi < x.hi at l
    exact ⟨by unfold a;unfold Away at e;omega,(t.gap.2 _ (sb hx)).2⟩
  have other := (ih W last R B (t.sub sw sb (fun _ h => ⟨(right _ h).le,(t.fit _ (sw h)).2⟩) v)).1
  have l := left.join (Z:=Y) other (show Disjoint A B from disjoint_sdiff_self_right)
    le_rfl le_rfl le_rfl
  have j : U ∪ W = F := union_sdiff_of_subset su
  have k : A ∪ B = I := union_sdiff_of_subset sa
  have d : Disjoint U W := disjoint_sdiff_self_right
  rw [k,← sum_union d,← card_union_of_disjoint d,← card_union_of_disjoint uniq,← image_union,j] at l
  exact ⟨l,fun i m => False.elim (no ⟨i,m⟩)⟩

theorem Panel.parse (t : Panel P K h F D tag Y I) : Parsed P K h F D tag Y I := by
  induction F using Finset.strongInductionOn generalizing Y I with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with e|ne
    · subst F
      refine ⟨by simpa using Layout.flat (P:=P) (K:=K) (h:=h) (Y:=Y) t.gap,?_⟩
      exact fun _ l => False.elim (not_mem_empty _ l.1)
    by_cases b : ∃ i, Outer F D i
    · obtain ⟨i,u⟩ := b
      exact t.wrap u (fun _ q => ih _ (erase_ssubset u.1) q)
    exact t.divide ne b (fun _ s _ _ q => ih _ s q)

theorem Panel.partition (t : Panel P K h F D tag Y I) (s : P.Singles I K h)
    (fit : K ⊆ range (n+1))
    (bound : #K ≤ (∑ x ∈ I, Slice.count K x) + ∑ i ∈ F, (D i).count K) :
    P.Partition K h #I #F #(F.image tag) :=
  ⟨fit,I,Y,_,rfl,s,t.parse.1,bound⟩
end CycleLengths.Arrangement
