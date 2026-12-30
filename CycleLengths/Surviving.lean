import CycleLengths.Erasure
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} {a b d : ℕ} {C : Tracks G a b}
  {F : Finset Link}

def weight (E : C.P.Erasure d) (H : C.Q.Erasure d) (p : Link) :=
  E.rank p.1 + H.rank p.2 + 1

lemma equal_weight (E : C.P.Erasure d) (H : C.Q.Erasure d)
    (fit : C.Edges F) (div : C.Divisible d) (big : 2<d)
    (live : ∀ p ∈ F, p.1 ∉ E.removed ∧ p.2 ∉ H.removed)
    (same : ∀ p ∈ F, ∀ q ∈ F, weight E H p = weight E H q) : #F ≤ 2 := by
  have cmp (p) (hp : p ∈ F) (q) (hq : q ∈ F) (le : p.2 ≤ q.2) : q.1 ≤ p.1 := by
    have eq := same p hp q hq
    unfold weight at eq
    have r : H.rank p.2 ≤ H.rank q.2 := by
      rcases le.eq_or_lt with u|u
      · rw [u]
      exact (H.strict u (live _ hp).2).le
    by_contra! t
    have := E.strict t (live _ hp).1
    omega
  have o : Ordered d F := by
    intro p hp q hq t
    have r := cmp _ hp _ hq t.le
    have u := H.strict t (live _ hp).2
    have eq := same p hp q hq
    unfold weight at eq
    have ne : q.1 ≠ p.1 := by intro e;rw [e] at eq;omega
    exact reversed_mod div (fit _ hp) (fit _ hq) (lt_of_le_of_ne r ne) t
  exact o.two big (fun p hp q hq e =>
    Prod.ext (Nat.le_antisymm (cmp _ hq _ hp e.ge) (cmp _ hp _ hq e.le)) e)

lemma weight_count (E : C.P.Erasure d) (H : C.Q.Erasure d)
    (fit : C.Edges F) (div : C.Divisible d) (big : 2<d)
    (live : ∀ p ∈ F, p.1 ∉ E.removed ∧ p.2 ∉ H.removed) :
    #F ≤ 2*(#(residues d (C.P.joined C.Q))*((a+b+1-d*(E.loss+H.loss))/d+1)) := by
  let m := a+b+1-d*(E.loss+H.loss)
  let code := fun p => ((weight E H p:ZMod d),weight E H p/d)
  let T := residues d (C.P.joined C.Q) ×ˢ range (m/d+1)
  have maps (p) (hp : p ∈ F) : code p ∈ T := by
    obtain ⟨x,y⟩ := live p hp
    obtain ⟨l,r,g⟩ := fit p hp
    have le : weight E H p ≤ m := by
      have := E.limit l
      have := H.limit r
      unfold m weight
      rw [Nat.mul_add]
      omega
    refine mem_product.mpr ⟨?_,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right le))⟩
    refine mem_image.mpr ⟨_,direct (fit p hp),?_⟩
    simp only [code,weight,Nat.cast_add,E.modular x,H.modular y]
  have small (j) (_ : j ∈ T) : #(F.filter fun p => code p = j) ≤ 2 := by
    apply equal_weight E H (fun _ hx => fit _ (mem_filter.mp hx).1) div big
      (fun _ hx => live _ (mem_filter.mp hx).1)
    intro p hp q hq
    have e := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    obtain ⟨u,v⟩ := Prod.mk.inj e
    have l := Nat.mod_add_div (weight E H p) d
    rw [show weight E H p%d = weight E H q%d from
      (ZMod.natCast_eq_natCast_iff _ _ _).mp u,v,Nat.mod_add_div] at l
    exact l.symm
  have c := card_le_mul_card_image_of_maps_to maps 2 small
  unfold T at c
  rwa [card_product,card_range] at c

lemma lost_count (E : C.P.Erasure d) (fit : C.Edges F)
    (div : C.Divisible d) (big : 2<d) (r : 2 ≤ #(residues d (C.P.joined C.Q))) :
    #(F.filter fun p => p.1 ∈ E.removed) ≤ #(residues d (C.P.joined C.Q))*E.loss := by
  let B := fun i => F.filter fun p => p.1 ∈ inside Segment.left Segment.right i
  have sub : F.filter (fun p => p.1 ∈ E.removed) ⊆ E.A.biUnion B := by
    intro p hp
    obtain ⟨h,v⟩ := mem_filter.mp hp
    obtain ⟨i,hi,u⟩ := mem_biUnion.mp v
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨h,u⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  unfold Segment.Erasure.loss
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => lost_links (fun _ hx => fit _ (mem_filter.mp hx).1)
    (E.ok i hi) (fun _ hx => mem_Ioo.mp (mem_filter.mp hx).2) div big r

lemma joined_swap (C : Tracks G a b) : C.Q.joined C.P = C.P.joined C.Q :=
  Subset.antisymm (Segment.joined_reverse C.P C.Q) (Segment.joined_reverse C.Q C.P)

lemma count_links (E : C.P.Erasure d) (H : C.Q.Erasure d) (fit : C.Edges F)
    (div : C.Divisible d) (big : 2<d) (r : 2 ≤ #(residues d (C.P.joined C.Q))) :
    #F ≤ 2*(#(residues d (C.P.joined C.Q))*((a+b+1-d*(E.loss+H.loss))/d+1)) +
      #(residues d (C.P.joined C.Q))*(E.loss+H.loss) := by
  let A := F.filter fun p => p.1 ∉ E.removed ∧ p.2 ∉ H.removed
  let B := F.filter fun p => p.1 ∈ E.removed
  let D := F.filter fun p => p.2 ∈ H.removed
  have sub : F ⊆ A ∪ (B ∪ D) := by
    intro p hp
    simp only [A,B,D,mem_union,mem_filter,hp,true_and]
    tauto
  have h := weight_count (F:=A) E H (fun _ hx => fit _ (mem_filter.mp hx).1) div big
    (fun _ hx => (mem_filter.mp hx).2)
  have u : #B ≤ _ := lost_count E fit div big r
  let S := F.image Prod.swap
  have g : C.swap.Edges S := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (fit q hq).swap
  have c : C.swap.P.joined C.swap.Q = C.P.joined C.Q := C.joined_swap
  have v := lost_count (C:=C.swap) H g div.swap big (by rwa [c])
  rw [c] at v
  have t : #D ≤ #(S.filter fun p => p.1 ∈ H.removed) := by
    refine card_le_card_of_injOn Prod.swap ?_ (fun _ _ _ _ e => Prod.swap_injective e)
    intro p hp
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  rw [Nat.mul_add #(residues d (C.P.joined C.Q)) E.loss H.loss]
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add h ((card_union_le _ _).trans (Nat.add_le_add u (t.trans v))))
end CycleLengths.Links.Tracks
