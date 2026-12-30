import CycleLengths.Tiling

namespace CycleLengths.Raise
open Finset Mesh
variable {P S : Finset Row} {X H E : Row} {N q e L v : ℕ}

lemma TilingCost (tile : Tiling P H) (E : Row) :
    ∑ J ∈ P, #(J ∩ E) ≤ #E := by
  have dis : (P : Set Row).PairwiseDisjoint (fun J => J ∩ E) :=
    fun _ hu _ hv h => (tile.dis hu hv h).mono inter_subset_left inter_subset_left
  rw [← card_biUnion dis]
  apply card_le_card
  intro x hx
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
  exact (mem_inter.mp h).2

lemma irregular_cost (ep : 0<e) (hp : 0<q) (large : 2*q ≤ N) (size : 2*q*L ≤ v)
    (mem : H ∈ grid N q) (hx : X ∈ S) (fail : ¬Regular X H (1/e) L) :
    #H ≤ L*#(H ∩ exceptions N q e v S) := by
  unfold Regular at fail
  push_neg at fail
  obtain ⟨J,sub,int,l,h⟩ := fail
  have a := sub.trans ((grid_tiling (by omega) hp).sub mem)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp mem
  have b := (block_size hp (mem_range.mp hy) large).1
  have big : N ≤ v*#J := by
    apply le_trans (b.trans (Nat.mul_le_mul_left _ l))
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ size
  have bad : Bad N q e v X J :=
    ⟨a,int,big,y,sub,(div_lt_iff₀' (Nat.cast_pos.mpr ep)).mp h⟩
  refine l.trans (Nat.mul_le_mul_left L (card_le_card ?_))
  intro x hx'
  exact mem_inter.mpr ⟨sub hx',exceptional_iff.mpr ⟨X,hx,J,bad,hx'⟩⟩

structure Uniform (P G S : Finset Row) (H : Row) (D B L c : ℕ) (η : ℚ) : Prop where
  tile : Tiling P H
  small : #P ≤ D
  sizes : ∀ J ∈ P, #H ≤ D*#J ∧ B*#J ≤ 2*#H
  sub : G ⊆ P
  lost : c*(∑ J ∈ P \ G, #J) ≤ #H
  flat : ∀ J ∈ G, ∀ X ∈ S, Regular X J η L

/-- Uniform cells with simultaneous control for a family of at most m sets. -/
theorem uniform (B L c m : ℕ) (ep : 0<e) :
    ∃ D : ℕ, 0<D ∧ ∀ N : ℕ, D ≤ N → ∀ S : Finset Row, #S ≤ m →
      ∃ P G, Uniform P G S (range N) D B L c (1/e) := by
  classical
  let U := fun q => 2*q*L+1
  obtain ⟨Q,spec,body⟩ := lemma3_7 e (c*L) B m U (fun _ => Nat.succ_pos _)
  let D := 2*Q.sup id+1
  have dp : 0<D := Nat.succ_pos _
  refine ⟨D,dp,?_⟩
  intro N hn S hs
  obtain ⟨q,hq,good⟩ := body N (dp.trans_le hn) S hs
  have qb := (spec q hq).1
  have hp : 0<q := by omega
  have ql : q ≤ Q.sup id := le_sup (f:=id) hq
  have qd : 2*q ≤ D := by unfold D;omega
  let P := grid N q
  let G := P.filter fun J => ∀ X ∈ S, Regular X J (1/e) L
  have tile : Tiling P (range N) := grid_tiling (dp.trans_le hn) hp
  refine ⟨P,G,tile,?_,?_,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  · exact card_image_le.trans ((card_range _).le.trans (by omega))
  · intro J hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    obtain ⟨a,b⟩ := block_size hp (mem_range.mp hy) (qd.trans hn)
    rw [card_range]
    exact ⟨a.trans (Nat.mul_le_mul_right _ qd),(Nat.mul_le_mul_right _ qb.le).trans b⟩
  let E := exceptions N q e (U q) S
  have l : ∑ J ∈ P \ G, #J ≤ L * ∑ J ∈ P \ G, #(J ∩ E) := by
    rw [mul_sum]
    apply sum_le_sum
    intro J hj
    obtain ⟨g,u⟩ := mem_sdiff.mp hj
    have no : ¬∀ X ∈ S, Regular X J (1/e) L := fun h => u (mem_filter.mpr ⟨g,h⟩)
    push_neg at no
    obtain ⟨X,hx,v⟩ := no
    exact irregular_cost ep hp (qd.trans hn) (Nat.le_succ _) g hx v
  have t : ∑ J ∈ P \ G, #(J ∩ E) ≤ #E :=
    (sum_le_sum_of_subset sdiff_subset).trans (TilingCost tile E)
  rw [card_range]
  exact (Nat.mul_le_mul_left c (l.trans (Nat.mul_le_mul_left L t))).trans
    (by rw [← Nat.mul_assoc];exact good)
end CycleLengths.Raise
