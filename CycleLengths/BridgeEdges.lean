import CycleLengths.BridgePairs
namespace CycleLengths.Example
open Finset SimpleGraph
variable {n a b i j k l x y z m s r p u : ℕ} {f h : ℕ → ℕ} {R : ℕ → ℕ → Prop}
  {G : SimpleGraph (Fin (n+1))} {C : RingOrder G l}

def joinEdge (n : ℕ) (e : ℕ × ℕ) := s(ix n e.1,ix n e.2)

lemma pair_inj (u : 6 ≤ r) (b : 2*r ≤ n) : Set.InjOn (joinEdge n) ↑(pairs n r) := by
  rintro ⟨i,j⟩ a ⟨x,y⟩ d e
  obtain ⟨h,k,_,g⟩ := pairs_unique u b a
  obtain ⟨l,m,_⟩ := pairs_unique u b d
  rcases Sym2.eq_iff.mp e with ⟨c,f⟩|⟨c,f⟩
  · exact Prod.ext (ix_inj h l c) (ix_inj k m f)
  have := ix_inj h m c
  have := ix_inj k l f
  subst y;subst x
  exact (g d).elim

lemma pair_edges (u : 6 ≤ r) (b : 2*r ≤ n) [Fintype (graph n (bridge r)).edgeSet] :
    (graph n (bridge r)).edgeFinset=(pairs n r).image (joinEdge n) := by
  apply Subset.antisymm
  · intro e
    refine Sym2.inductionOn e ?_
    intro x y a
    rw [mem_edgeFinset,mem_edgeSet] at a
    have h := (bridge_pairs u b (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ y.isLt)).mp a.2
    rcases h with k|k
    · exact mem_image.mpr ⟨_,k,by simp only [joinEdge,ix_self]⟩
    exact mem_image.mpr ⟨_,k,by simp only [joinEdge,ix_self];exact Sym2.eq_swap⟩
  intro e a
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp a
  obtain ⟨l,m,k,_⟩ := pairs_unique u b h
  rw [mem_edgeFinset,joinEdge,mem_edgeSet]
  exact ⟨fun e => k (ix_inj l m e),by
    simp only [ix_val l,ix_val m]
    exact (bridge_pairs u b l m).mpr (.inl h)⟩

lemma bridge_size (u : 6 ≤ r) (size : n+1=2*r+r^2) :
    Nat.card (graph n (bridge r)).edgeSet=2*r^2 := by
  classical
  have b : 2*r ≤ n := by have := Nat.mul_le_mul u u;rw [sq] at size;omega
  rw [Nat.card_eq_fintype_card,← edgeFinset_card,pair_edges u b,
    card_image_of_injOn (pair_inj u b),pairs_count u size]
end CycleLengths.Example
