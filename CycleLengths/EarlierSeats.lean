import CycleLengths.CloseCounts
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G n} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

variable {p q : ℕ → ℕ}

def front (W : Row) (p q : ℕ → ℕ) := W.filter (fun x => p x < q x)

structure Seats (Q : Segment G n) (Y W : Row) (p q : ℕ → ℕ) (m : ℕ) : Prop where
  unique : Set.InjOn p ↑W
  count : #(W.image q) ≤ m
  bounds : ∀ i ∈ W, p i ≤ n ∧ q i ≤ n
  skip : ∀ i ∈ W, p i ∉ Y
  adj : ∀ i ∈ W, G.Adj (Q.v (p i)) (Q.v (q i))

open Segment

lemma Seats.earlier (v : Seats Q Y W p q m) :
    ∃ C E, Q.Earlier C E ∧ #C ≤ m ∧ Disjoint Y (C.biUnion E) ∧
      #(C.biUnion E)=#(front W p q) := by
  let C := W.image q
  let F := front W p q
  let E := fun j => (F.filter (fun i => q i=j)).image p
  have e : C.biUnion E=F.image p := by
    ext x
    simp only [E,C,mem_biUnion,mem_image,mem_filter]
    constructor
    · rintro ⟨_,_,i,⟨h,_⟩,rfl⟩
      exact ⟨_,h,rfl⟩
    rintro ⟨i,h,rfl⟩
    exact ⟨_,⟨_,(mem_filter.mp h).1,rfl⟩,i,⟨h,rfl⟩,rfl⟩
  have sub : F ⊆ W := filter_subset _ _
  refine ⟨C,E,⟨?_,?_,?_⟩,v.count,?_,?_⟩
  · intro a _ b _ ne
    apply disjoint_left.mpr
    intro x h t
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,l⟩ := mem_image.mp t
    obtain ⟨r,rfl⟩ := mem_filter.mp hi
    obtain ⟨s,rfl⟩ := mem_filter.mp hj
    exact ne (congrArg q (v.unique (sub r) (sub s) l.symm))
  · intro j hj
    obtain ⟨i,h,rfl⟩ := mem_image.mp hj
    exact (v.bounds i h).2
  · intro j _ x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨r,rfl⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp r).2,v.adj _ (sub r)⟩
  · rw [e]
    apply disjoint_left.mpr
    intro x hx y
    obtain ⟨i,h,rfl⟩ := mem_image.mp y
    exact v.skip _ (sub h) hx
  rw [e];exact card_image_of_injOn (fun _ h _ k => v.unique (sub h) (sub k))

lemma Seats.later (v : Seats Q Y W p q m) (s : Y ⊆ range (n+1)) :
    ∃ C E, Q.flip.Earlier C E ∧ #C ≤ m ∧ Disjoint (reflect n Y) (C.biUnion E) ∧
      #(C.biUnion E)=#(front W q p) := by
  let a := fun i => n-p i
  let b := fun i => n-q i
  have w : Seats Q.flip (reflect n Y) W a b m := by
    constructor
    · intro i hi j hj e
      have := v.bounds i hi
      have := v.bounds j hj
      apply v.unique hi hj
      unfold a at e;omega
    · have eq : W.image b=reflect n (W.image q) := by rw [reflect,image_image];rfl
      rw [eq];exact card_image_le.trans v.count
    · exact fun _ _ => ⟨Nat.sub_le _ _,Nat.sub_le _ _⟩
    · intro i h u
      obtain ⟨j,hj,e⟩ := mem_image.mp u
      have := mem_range.mp (s hj)
      have := v.bounds i h
      apply v.skip _ h
      unfold a at e
      rwa [show p i=j by omega]
    intro i h
    obtain ⟨x,y⟩ := v.bounds i h
    simp only [Segment.flip,a,b,Nat.sub_sub_self x,Nat.sub_sub_self y]
    exact v.adj _ h
  have e : front W a b=front W q p := by
    apply filter_congr
    intro i h
    have := v.bounds i h
    unfold a b;omega
  rw [← e];exact w.earlier
end CycleLengths.Cutting
