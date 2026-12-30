import CycleLengths.Segments
namespace CycleLengths
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

lemma two_colour (E : ℕ → ℕ → Prop) (up : ∀ i j, E i j → i < j)
    (uniq : ∀ i j k, E i j → E i k → j=k) (S : Finset ℕ) :
    ∃ c : ℕ → Bool, ∀ i ∈ S, ∀ j ∈ S, E i j → c i ≠ c j := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    case neg =>
      refine ⟨fun _ => false,?_⟩
      simp [not_nonempty_iff_eq_empty.mp h]
    obtain ⟨a,ha,lo⟩ := exists_min_image S id h
    obtain ⟨c,hc⟩ := ih _ (erase_ssubset ha)
    obtain ⟨b,hb⟩ : ∃ b : Bool, ∀ j, E a j → b ≠ c j := by
      by_cases u : ∃ j, E a j
      · obtain ⟨j,ej⟩ := u
        refine ⟨!c j,fun k ek => ?_⟩
        rw [uniq a k j ek ej]
        simp
      exact ⟨false,fun j h' => (u ⟨j,h'⟩).elim⟩
    refine ⟨fun i => if i=a then b else c i,?_⟩
    intro i hi j hj e
    have ai : a ≤ i := lo i hi
    have := up i j e
    have ne : j ≠ a := by omega
    by_cases t : i=a
    · subst i;simpa [ne] using hb j e
    simpa [ne,t] using hc i (mem_erase.mpr ⟨t,hi⟩) j (mem_erase.mpr ⟨ne,hj⟩) e

namespace Segment
abbrev Edge := ℕ × ℕ
abbrev left : Edge → ℕ := Prod.fst
abbrev right : Edge → ℕ := Prod.snd
abbrev gain (i : Edge) := right i-left i-1
def Nested (A : Finset Edge) := ∀ i ∈ A, ∀ j ∈ A,
    ¬ (left i < left j ∧ left j < right i ∧ right i < right j)
def crossing (P : Segment G n) (p q : ℕ) :=
  ∃ a b, P.chord a p ∧ P.chord b q ∧ a<b ∧ b<p ∧ p<q
variable {P : Segment G n} {A : Finset Edge}

lemma crossing_unique (big : 2 < P.modulus) {p q r : ℕ}
    (hq : P.crossing p q) (hr : P.crossing p r) : q=r := by
  obtain ⟨a,c,ap,cq,ac,cp,pq⟩ := hq
  obtain ⟨a',b,ap',br,ab,bp,pr⟩ := hr
  obtain ⟨i,ip,ib,ic⟩ : ∃ i, P.chord i p ∧ i<b ∧ i<c := by
    by_cases h : a≤a'
    · exact ⟨a,ap,by omega,ac⟩
    exact ⟨a',ap',ab,by omega⟩
  rcases lt_trichotomy q r with l|l|l
  · exact (unique_later big ip br cq ib ic bp cp pq l).elim
  · exact l
  exact (unique_later big ip cq br ic ib cp bp pr l).elim

lemma half_nested (big : 2 < P.modulus) (ok : ∀ i ∈ A, P.chord (left i) (right i)) :
    ∃ T ⊆ A, Nested T ∧ #A ≤ 2*#T := by
  obtain ⟨c,hc⟩ := two_colour P.crossing (by
    rintro i j ⟨a,b,_,_,_,_,h⟩;exact h)
    (fun _ _ _ => crossing_unique big) (A.image right)
  let T := fun b => A.filter (fun i => c (right i) = b)
  have nested (b) : Nested (T b) := by
    intro i hi j hj h
    obtain ⟨u,e⟩ := mem_filter.mp hi
    obtain ⟨v,f⟩ := mem_filter.mp hj
    exact hc _ (mem_image_of_mem _ u) _ (mem_image_of_mem _ v)
      ⟨_,_,ok i u,ok j v,h⟩ (e.trans f.symm)
  have sub : A ⊆ T true ∪ T false := by
    intro i hi
    cases h : c (right i) <;> simp [T,hi,h]
  have b := (card_le_card sub).trans (card_union_le _ _)
  by_cases t : #A ≤ 2*#(T true)
  · exact ⟨_,filter_subset _ _,nested true,t⟩
  exact ⟨T false,filter_subset _ _,nested false,by omega⟩

lemma contained (a : Edge) (h : ∀ i ∈ A, left a ≤ left i ∧ right i ≤ right a ∧
      left i + 1 < right i ∧ i ≠ a) (pa : Pack left right A) (lo : left a+1 < right a) :
    (∑ i ∈ A, gain i) < gain a := by
  let f := fun i => Ico (left i) (right i)
  have dis : (A : Set Edge).PairwiseDisjoint f := by
    intro i hi j hj ne
    have t := pa i hi j hj ne
    apply disjoint_left.mpr
    intro x h₁ h₂
    have := mem_Ico.mp h₁
    have := mem_Ico.mp h₂
    omega
  have sub : A.biUnion f ⊆ f a := by
    intro x hx
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hx
    have := mem_Ico.mp e
    have := h i hi
    rw [show f a = Ico (left a) (right a) from rfl,mem_Ico];omega
  have len (i) (hi : i ∈ A) : #(f i) = gain i+1 := by
    have := h i hi
    unfold f gain
    rw [Nat.card_Ico];omega
  have b := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl len,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one] at b
  change _ ≤ #(Ico (left a) (right a)) at b
  rw [Nat.card_Ico] at b
  by_cases e : 2 ≤ #A
  · unfold gain at *;omega
  by_cases hn : A.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]; unfold gain;omega
  have := card_pos.mpr hn
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : #A=1)
  obtain ⟨u,v,t,ne⟩ := h i (mem_singleton_self _)
  have diff : left a ≠ left i ∨ right i ≠ right a := by
    by_contra! bad
    exact ne (Prod.ext bad.1.symm bad.2)
  rw [sum_singleton]
  unfold gain
  omega

/-- A nested class gives a packing with gain at least d times its cardinality. -/
lemma nested_pack (ok : ∀ i ∈ A, P.chord (left i) (right i)) (hn : Nested A) :
    ∃ T ⊆ A, Pack left right T ∧ P.modulus * #A ≤ (∑ i ∈ T, gain i) ∧
      ∃ Z : Finset ℕ, #Z = #A+1 ∧ ∀ z ∈ Z, z ≤ (∑ i ∈ T, gain i) ∧
        ∃ U ⊆ A, Pack left right U ∧ (∑ i ∈ U, gain i) = z := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hs : A.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hs]
      refine ⟨∅,by simp,by simp [Pack],by simp, {0},by simp,?_⟩
      intro z hz
      rw [mem_singleton.mp hz]
      exact ⟨by simp,∅,by simp,by simp [Pack],by simp⟩
    obtain ⟨a,ha,high⟩ := exists_max_image A gain hs
    obtain ⟨T,st,pa,low,Z,cz,realize⟩ := ih _ (erase_ssubset ha)
      (fun i hi => ok _ (mem_erase.mp hi).2)
      (fun i hi j hj => hn _ (mem_erase.mp hi).2 _ (mem_erase.mp hj).2)
    let B := T.filter fun i => right i ≤ left a ∨ right a ≤ left i
    let D := T \ B
    have bt : B ⊆ T := filter_subset _ _
    have dt : D ⊆ T := sdiff_subset
    have sub : T ⊆ A := Subset.trans st (erase_subset _ _)
    have aa := (ok a ha).1
    have inside' (i : Edge) (hi : i ∈ D) :
        left a ≤ left i ∧ right i ≤ right a ∧ left i+1 < right i ∧ i ≠ a := by
      obtain ⟨t,no⟩ := mem_sdiff.mp hi
      have ne := (mem_erase.mp (st t)).1
      have k := (ok i (sub t)).1
      have m := high i (sub t)
      have f := hn i (sub t) a ha
      have g := hn a ha i (sub t)
      have nd : ¬ (right i ≤ left a ∨ right a ≤ left i) := fun h => no (mem_filter.mpr ⟨t,h⟩)
      unfold gain at m
      exact ⟨by omega,by omega,k,ne⟩
    have diff := contained a inside' (fun i hi j hj => pa _ (dt hi) _ (dt hj)) aa
    have dv : P.modulus ∣ ∑ i ∈ D, gain i := dvd_sum fun i hi => dvd (single (ok i (sub (dt hi))))
    have dg : P.modulus ∣ gain a := dvd (single (ok a ha))
    have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt diff) (Nat.dvd_sub dg dv)
    have fresh : a ∉ B := fun h => (mem_erase.mp (st (bt h))).1 rfl
    have nb : Pack left right (insert a B) := by
      intro i hi j hj ne
      rcases mem_insert.mp hi with ei|si
      · subst i
        exact (mem_filter.mp ((mem_insert.mp hj).resolve_left ne.symm)).2.symm
      rcases mem_insert.mp hj with ej|sj
      · subst j; exact (mem_filter.mp si).2
      exact pa _ (bt si) _ (bt sj) ne
    have ss := insert_subset ha (Subset.trans bt sub)
    refine ⟨insert a B,ss,nb,?_⟩
    have total : (∑ i ∈ D, gain i) + ∑ i ∈ B, gain i = ∑ i ∈ T, gain i := sum_sdiff bt
    have ec := card_erase_add_one ha
    constructor
    · rw [sum_insert fresh,← ec,Nat.mul_succ]
      omega
    let t := ∑ i ∈ insert a B, gain i
    have gt : (∑ i ∈ T, gain i) < t := by unfold t; rw [sum_insert fresh]; omega
    have tnot : t ∉ Z := fun h => not_le_of_gt gt (realize _ h).1
    refine ⟨insert t Z,by rw [card_insert_of_not_mem tnot,cz];omega,?_⟩
    intro z hz
    rcases mem_insert.mp hz with e|u
    · subst z;exact ⟨le_rfl,_,ss,nb,rfl⟩
    obtain ⟨hz,U,sU,pU,eU⟩ := realize z u
    exact ⟨hz.trans gt.le,U,Subset.trans sU (erase_subset _ _),pU,eU⟩
end Segment
end CycleLengths
