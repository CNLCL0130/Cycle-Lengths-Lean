import CycleLengths.PairCost
import CycleLengths.Inversions
namespace CycleLengths.Links
open Finset SimpleGraph
open scoped Pointwise
universe u
variable {f : ℕ → ℕ} {S T U : Row}

lemma skipped (g : Weak f S T) (h : Inversion f T) (v : Weak f T U) : Before f S U := by
  obtain ⟨i,hi,j,hj,e,_⟩ := h
  intro x hx y hy
  exact ⟨(g _ hx _ hi).1.trans (v _ hi _ hy).1,
    ((g _ hx _ hj).2.trans_lt e).trans_le (v _ hi _ hy).2⟩

theorem alternate (L : List Row) (pw : L.Pairwise (Weak f)) (h : ∀ B ∈ L, Inversion f B) :
    ∃ A B : List Row, (∀ X ∈ A, X ∈ L) ∧ (∀ X ∈ B, X ∈ L.tail) ∧
      A.Pairwise (Before f) ∧ B.Pairwise (Before f) ∧ mass L = mass A + mass B := by
  induction L with
  | nil => exact ⟨[],[],by simp [mass]⟩
  | cons x L ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp pw
    obtain ⟨A,B,sa,sb,pa,pb,e⟩ := ih b (fun X hx => h X (List.mem_cons_of_mem _ hx))
    refine ⟨x::B,A,?_,sa,List.pairwise_cons.mpr ⟨?_,pb⟩,pa,?_⟩
    · intro X hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_of_mem_tail (sb _ hx))
    · intro X hx
      have m := sb _ hx
      cases L with
      | nil => simp at m
      | cons z L =>
        exact skipped (a z (by simp)) (h z (by simp)) ((List.pairwise_cons.mp b).1 X m)
    simp only [mass,List.map_cons,List.sum_cons] at *
    omega

theorem strict_selection (S : Row) (f : ℕ → ℕ) :
    ∃ L : List Row, L.Pairwise (Before f) ∧ (∀ B ∈ L, B ⊆ S ∧ Inversion f B) ∧
      #S ≤ #(sums S f) + 6*mass L := by
  obtain ⟨L,p,h,c⟩ := inversions f S
  obtain ⟨A,B,sa,sb,pa,pb,e⟩ := alternate L p (fun _ hx => (h _ hx).2)
  rcases le_total (mass A) (mass B) with l|l
  · exact ⟨B,pb,fun _ hx => h _ (List.mem_of_mem_tail (sb _ hx)),by omega⟩
  exact ⟨A,pa,fun _ hx => h _ (sa _ hx),by omega⟩

namespace Tracks
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {C : Tracks G a b}

lemma block_pair (h : C.Fits S f) (sp : Spaced S) (bl : Inversion f S) :
    ∃ J, C.Provides S f J ∧ #S ≤ 2*cost*(#J-1) := by
  obtain ⟨p,hp,q,hq,e,g⟩ := bl
  let U := S.filter fun x => f x < f p
  let W := S.filter fun x => f q < f x
  have a : U ⊆ S := filter_subset _ _
  have b : W ⊆ S := filter_subset _ _
  have ca : ∀ x ∈ U, p+2 ≤ x ∧ f x < f p := by
    intro x hx
    have := (g _ (a hx)).1
    exact ⟨sp _ hp _ (a hx) (lt_of_le_of_ne this (by rintro rfl;have := (mem_filter.mp hx).2;omega)),
      (mem_filter.mp hx).2⟩
  have cb : ∀ x ∈ W, x+2 ≤ q ∧ f q < f x := by
    intro x hx
    have := (g _ (b hx)).2
    exact ⟨sp _ (b hx) _ hq (lt_of_le_of_ne this (by rintro rfl;have := (mem_filter.mp hx).2;omega)),
      (mem_filter.mp hx).2⟩
  have all : S ⊆ U ∪ W := by
    intro x hx
    simp only [U,W,mem_filter,mem_union,hx,true_and]
    omega
  have c := (card_le_card all).trans (card_union_le _ _)
  rcases le_total (#U) (#W) with l|l
  · obtain ⟨J,j,m⟩ := right_twins (close_induction (#W+1)) (Nat.lt_succ_self _) h hq b cb
    exact ⟨J,j,by rw [Nat.mul_assoc];omega⟩
  obtain ⟨J,j,m⟩ := left_twins (close_induction (#U+1)) (Nat.lt_succ_self _) h hp a ca
  exact ⟨J,j,by rw [Nat.mul_assoc];omega⟩

lemma double_chain (h : C.Fits S f) (sp : Spaced S) (L : List Row) (pw : L.Pairwise (Before f))
    (g : ∀ B ∈ L, B ⊆ S ∧ Inversion f B) :
    ∃ J, C.Provides (rows L) f J ∧ mass L ≤ 2*cost*(#J-1) := by
  induction L with
  | nil => exact ⟨_,zero_provides,by simp [mass]⟩
  | cons B L ih =>
    obtain ⟨s,t⟩ := g B (by simp)
    obtain ⟨J,j,v⟩ := block_pair (h.sub s) (fun _ x _ y => sp _ (s x) _ (s y)) t
    obtain ⟨a,b⟩ := List.pairwise_cons.mp pw
    have m : ∀ D ∈ L, D ⊆ S ∧ Inversion f D := fun _ hx => g _ (List.mem_cons_of_mem _ hx)
    by_cases e : L=[]
    · exact ⟨J,by simpa [rows,e] using j,by simpa [mass,e] using v⟩
    have ne : (rows L).Nonempty := by
      cases L with
      | nil => contradiction
      | cons X L =>
        obtain ⟨x,hx⟩ := (m X (by simp)).2.pos
        exact ⟨x,rows_iff.mpr ⟨X,by simp,hx⟩⟩
    obtain ⟨K,k,w⟩ := ih b m
    refine ⟨J+K,j.add k t.pos ne (before_rows a),?_⟩
    have pj : J.Nonempty := ⟨0,j.1⟩
    have pk : K.Nonempty := ⟨0,k.1⟩
    have := card_pos.mpr pj
    have := card_pos.mpr pk
    have := sum_lower pj pk
    have le := Nat.mul_le_mul_left (2*cost) (show #J-1+(#K-1) ≤ #(J+K)-1 by omega)
    rw [Nat.mul_add] at le
    change #B+mass L ≤ _
    omega

lemma spaced_count (h : C.Fits S f) (sp : Spaced S) :
    #S ≤ #(C.P.joined C.Q) + 12*cost*(#C.costs-1) := by
  obtain ⟨L,p,q,m⟩ := strict_selection S f
  obtain ⟨J,j,v⟩ := double_chain h sp L p q
  have c := j.realize (h.sub (rows_sub (fun _ hx => (q _ hx).1)))
  have le := v.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right c 1))
  have := sum_count h
  rw [Nat.mul_assoc] at le ⊢
  omega

lemma heads_count (C : Tracks G a b) :
    #(C.P.heads C.Q) ≤ 2*#(C.P.joined C.Q) + 24*cost*(#C.costs-1) := by
  obtain ⟨f,h⟩ := select_links (C:=C) (Subset.refl _)
  obtain ⟨T,s,p,m⟩ := parity (C.P.heads C.Q)
  have := spaced_count (h.sub s) p
  rw [Nat.mul_assoc] at this ⊢
  omega
end Tracks
end CycleLengths.Links
