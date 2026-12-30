import CycleLengths.Descending
import CycleLengths.Prescribed

namespace CycleLengths
open Finset SimpleGraph
universe u
namespace Links.Tracks
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {C : Tracks G a b} {S : Row}

lemma select_links (h : S ⊆ C.P.heads C.Q) : ∃ f, C.Fits S f := by
  classical
  have g (i : ℕ) : ∃ j, i ∈ S → i ≤ a ∧ j ≤ b ∧ G.Adj (C.P.v i) (C.Q.v j) := by
    by_cases hi : i ∈ S
    · obtain ⟨m,j,l,e⟩ := mem_filter.mp (h hi)
      exact ⟨j,fun _ => ⟨Nat.le_of_lt_succ (mem_range.mp m),l,e⟩⟩
    exact ⟨0,fun x => False.elim (hi x)⟩
  choose f gf using g
  exact ⟨f,gf⟩

lemma parity (S : Row) : ∃ T ⊆ S, Spaced T ∧ #S ≤ 2*#T := by
  let U := S.filter fun x => x%2=0
  let W := S.filter fun x => x%2=1
  have s : S ⊆ U ∪ W := by
    intro x hx
    simp only [U,W,mem_filter,mem_union,hx,true_and]
    omega
  have := (card_le_card s).trans (card_union_le _ _)
  rcases le_total (#U) (#W) with e|e
  · refine ⟨W,filter_subset _ _,?_,by omega⟩
    intro x hx y hy l
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  refine ⟨U,filter_subset _ _,?_,by omega⟩
  intro x hx y hy l
  have := (mem_filter.mp hx).2
  have := (mem_filter.mp hy).2
  omega

theorem close_induction (m : ℕ) : InductiveBound.{u} m cost := by
  induction m with
  | zero =>
    intro V G a b C S h
    omega
  | succ m ih =>
    intro V G a b C S h s
    by_contra! bad
    let p := #(C.P.joined C.Q)
    obtain ⟨f,fit⟩ := select_links s
    obtain ⟨T,sub,sp,l⟩ := parity S
    have t : #T ≤ m := (card_le_card sub).trans (Nat.le_of_lt_succ h)
    have ne : T.Nonempty := card_pos.mp (by omega)
    have pos : 0 < p := lt_of_lt_of_le (card_pos.mpr (ne.image _)) (sum_count (fit.sub sub))
    have sz : 16^(3+3)*(width*p) ≤ #T := by
      change 2*scale*width*p < #S at bad
      change scale*(width*p) ≤ #T
      rw [Nat.mul_assoc, Nat.mul_assoc] at bad
      omega
    have wp : 0 < width*p := Nat.mul_pos (by decide) pos
    have hf : Thin T f (width*p) := by
      intro y
      exact thin (fit.sub sub) y |>.trans (Nat.le_mul_of_pos_left _ (by decide))
    rcases rectangles hf wp 3 3 sz with g|g
    · obtain ⟨q⟩ := four g
      exact ascending ih t (fit.sub sub) sp pos q
    obtain ⟨q⟩ := four g
    exact descending ih t (fit.sub sub) pos q
end Links.Tracks

theorem lemma2_1 : Segment.Lemma2_1.{u} := by
  refine ⟨Links.cost,by decide,?_⟩
  intro V G a b P Q d
  exact Links.Tracks.close_induction (#(P.heads Q)+1) ⟨P,Q,d⟩ (P.heads Q)
    (Nat.lt_succ_self _) (Subset.refl _)

theorem lemma2_2 : Segment.Lemma2_2.{u} :=
  Segment.lemma2_2_of_lemma2_1 lemma2_1

theorem prescribed : Prescribed.{u} := prescribed_of_links lemma2_1

theorem theorem1 : Theorem1.{u} := theorem1_of_links lemma2_1
end CycleLengths
