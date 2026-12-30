import CycleLengths.BlockCount
namespace CycleLengths.Links
open Finset SimpleGraph
open scoped Pointwise
universe u
variable {S T : Row} {f : ℕ → ℕ}

def rows : List Row → Row
  | [] => ∅
  | B :: L => B ∪ rows L

lemma rows_iff {L : List Row} {x : ℕ} : x ∈ rows L ↔ ∃ B ∈ L, x ∈ B := by
  induction L with
  | nil => simp [rows]
  | cons B L ih =>
    rw [rows,mem_union,ih]
    simp

lemma rows_sub {L : List Row} (h : ∀ B ∈ L, B ⊆ S) : rows L ⊆ S := by
  intro x hx
  obtain ⟨B,b,g⟩ := rows_iff.mp hx
  exact h _ b g

lemma before_rows {L : List Row} (h : ∀ B ∈ L, Before f S B) : Before f S (rows L) := by
  intro x hx y hy
  obtain ⟨B,b,g⟩ := rows_iff.mp hy
  exact h _ b _ hx _ g

lemma Before.sums_lt (h : Before f S T) :
    ∀ x ∈ sums S f, ∀ y ∈ sums T f, x < y := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨a,b⟩ := h _ hi _ hj
  omega

lemma sum_gaps {A B J K : Finset ℤ} (sep : ∀ x ∈ A, ∀ y ∈ B, x < y)
    (p : J.Nonempty) (q : K.Nonempty) :
    #(A+J) + #(B+K) ≤ #((A ∪ B) + (J+K)) := by
  let u := J.max' p
  let v := K.min' q
  have hu : u ∈ J := max'_mem _ _
  have hv : v ∈ K := min'_mem _ _
  have dis : Disjoint ((A+J)+{v}) ((B+K)+{u}) := by
    apply disjoint_left.mpr
    intro z hz ht
    obtain ⟨x,hx,c,hc,rfl⟩ := mem_add.mp hz
    obtain ⟨y,hy,d,hd,e⟩ := mem_add.mp ht
    obtain ⟨a,ha,j,hj,rfl⟩ := mem_add.mp hx
    obtain ⟨b,hb,k,hk,rfl⟩ := mem_add.mp hy
    have := sep _ ha _ hb
    have : j ≤ u := le_max' _ _ hj
    have : v ≤ k := min'_le _ _ hk
    rw [mem_singleton.mp hc,mem_singleton.mp hd] at e
    omega
  have sub : ((A+J)+{v}) ∪ ((B+K)+{u}) ⊆ (A ∪ B)+(J+K) := by
    apply union_subset
    · rw [add_assoc]
      exact add_subset_add subset_union_left
        (add_subset_add (Subset.refl _) (singleton_subset_iff.mpr hv))
    rw [add_assoc,add_comm K]
    exact add_subset_add subset_union_right
      (add_subset_add (singleton_subset_iff.mpr hu) (Subset.refl _))
  have t := card_le_card sub
  rwa [card_union_of_disjoint dis,card_add_singleton,card_add_singleton] at t

namespace Tracks
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {C : Tracks G a b} {n L : ℕ}

def Totals (C : Tracks G a b) (S : Row) (f : ℕ → ℕ) (L w : ℕ) :=
  ∃ J, C.Allows S f J ∧ w ≤ 2*L*(#J-1)+#(sums S f) ∧
      w ≤ #(sums S f+J) + #(sums S f-J) + #(sums S f)

lemma Totals.add {w z : ℕ} (g : C.Totals S f L w) (h : C.Totals T f L z)
    (d : Before f S T) (pos : T.Nonempty) :
    C.Totals (S ∪ T) f L (w+z) := by
  obtain ⟨J,j,u,v⟩ := g
  obtain ⟨K,k,x,y⟩ := h
  have hj : J.Nonempty := ⟨0,j.1⟩
  have hk : K.Nonempty := ⟨0,k.1⟩
  have c : sums (S ∪ T) f = sums S f ∪ sums T f := image_union _ _
  have e : #(sums (S ∪ T) f) = #(sums S f)+#(sums T f) := by
    rw [c]
    exact card_union_of_disjoint (disjoint_left.mpr fun t a b => lt_irrefl t (d.sums_lt t a t b))
  refine ⟨J+K,j.add k d pos,?_,?_⟩
  · have l := sum_lower hj hk
    have := card_pos.mpr hj
    have := card_pos.mpr hk
    have m := Nat.mul_le_mul_left (2*L) (show #J-1+(#K-1) ≤ #(J+K)-1 by omega)
    rw [Nat.mul_add] at m
    omega
  have r := sum_gaps d.sums_lt hj hk
  have s := sum_gaps d.sums_lt hj.neg hk.neg
  rw [← c] at r
  rw [← c,← neg_add,← sub_eq_add_neg,← sub_eq_add_neg,← sub_eq_add_neg] at s
  omega

lemma totals (ih : InductiveBound.{u} n L) (sz : #S < n) (h : C.Fits S f)
    (sp : Spaced S) (l : List Row) (pw : l.Pairwise (Before f))
    (g : ∀ B ∈ l, B ⊆ S ∧ Block f B) : C.Totals (rows l) f L (mass l) := by
  induction l with
  | nil => exact ⟨_,zero_allows,by simp [mass]⟩
  | cons B l rec =>
    obtain ⟨sub,bl⟩ := g B (by simp)
    have bc : C.Totals B f L #B := block_count ih ((card_le_card sub).trans_lt sz)
      (h.sub sub) (fun _ x _ y => sp _ (sub x) _ (sub y)) bl
    obtain ⟨p,q⟩ := List.pairwise_cons.mp pw
    have gl : ∀ X ∈ l, X ⊆ S ∧ Block f X := fun x e => g x (List.mem_cons_of_mem _ e)
    by_cases e : l = []
    · simpa [e,mass,rows] using bc
    have ne : (rows l).Nonempty := by
      cases l with
      | nil => exact False.elim (e rfl)
      | cons X l =>
        obtain ⟨x,hx⟩ := (gl X (by simp)).2.pos
        exact ⟨x,rows_iff.mpr ⟨X,by simp,hx⟩⟩
    simpa only [rows,mass,List.map_cons,List.sum_cons] using
      bc.add (rec q gl) (before_rows p) ne

theorem accumulate (ih : InductiveBound.{u} n L) (sz : #S < n) (h : C.Fits S f)
    (sp : Spaced S) :
    ∃ J, C.Allows S f J ∧ #S ≤ 6*L*(#J-1)+3*#(sums S f) ∧
      #S ≤ 3*(#(sums S f+J) + #(sums S f-J) + #(sums S f)) := by
  obtain ⟨l,p,q,m⟩ := blocks f S
  have sub := rows_sub (fun _ hx => (q _ hx).1)
  have sub' : sums (rows l) f ⊆ sums S f := image_subset_image sub
  obtain ⟨J,j,u,v⟩ := totals ih sz h sp l p q
  have := card_le_card sub'
  have := card_le_card (add_subset_add sub' (Subset.refl J))
  have := card_le_card (sub_subset_sub sub' (Subset.refl J))
  refine ⟨J,j.mono sub,?_,by omega⟩
  rw [Nat.mul_assoc] at u ⊢
  omega
end Tracks
end CycleLengths.Links
