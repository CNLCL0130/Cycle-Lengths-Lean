import CycleLengths.Strip
namespace CycleLengths.Shorten
open Finset SimpleGraph Mesh Raise
variable {V : Type*} {G : SimpleGraph V} {n x y t k : ℕ} {P : Segment G n} {L M : List ℕ}

def dropped (n : ℕ) (L : List ℕ) := range (n+1) \ L.toFinset

namespace Reroute

lemma keeps (w : Reroute P L) : L.toFinset ⊆ range (n+1) :=
  fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (w.fit _ (List.mem_toFinset.mp hx)))

lemma size (w : Reroute P L) : #(dropped n L)+L.length=n+1 := by
  have v := card_sdiff_add_card_eq_card w.keeps
  rwa [List.toFinset_card_of_nodup w.simple,card_range] at v

lemma permute (w : Reroute P L) (v : Strip P 0 n M) (p : M.Perm L) : Reroute P M :=
  ⟨v,p.nodup_iff.mpr w.simple,fun i hi => w.fit i (p.mem_iff.mp hi)⟩

lemma start (w : Reroute P L) : w.path.v 0=P.v 0 :=
  congrArg _ w.strip.start
lemma finish (w : Reroute P L) : w.path.v (L.length-1)=P.v n :=
  congrArg _ w.strip.finish

lemma support (w : Reroute P L) {i} (hi : i ≤ L.length-1) :
    ∃ j ≤ n, j ∈ L ∧ P.v j=w.path.v i :=
  ⟨_,w.fit _ (entry_mem (w.index _ hi)),entry_mem (w.index _ hi),rfl⟩

lemma pull (w : Reroute P L) (p : w.path.Piece 0 (L.length-1) k (fun _ => True)) :
    P.Piece 0 n k (· ∈ L) := by
  obtain ⟨q,hq,l,r⟩ := p
  unfold Segment.Piece
  rw [← w.start,← w.finish]
  refine ⟨q,hq,l,?_⟩
  intro x hx
  obtain ⟨i,hi,_,v⟩ := r _ hx
  obtain ⟨j,hj,a,u⟩ := w.support hi
  exact ⟨j,hj,a,u.trans v⟩

lemma transfer (w : Reroute P L) (h : x ∈ w.path.savings) :
    #(dropped n L)+x ∈ P.savings := by
  classical
  obtain ⟨_,k,l,p⟩ := mem_filter.mp h
  have := w.size
  have := w.strip.long
  exact (w.pull p).save (by omega)

lemma attainable (w : Reroute P L) : #(dropped n L) ∈ P.savings := by
  simpa using w.transfer w.path.zero

theorem combine (w : Reroute P L) :
    #(P.savings ∩ range #(dropped n L)) + #w.path.savings ≤ #P.savings := by
  let d := #(dropped n L)
  have dis : Disjoint (P.savings ∩ range d) (slide d w.path.savings) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact not_le.mpr (mem_range.mp (mem_inter.mp hx).2) (slide_iff.mp hy).1
  have v : slide d w.path.savings ⊆ P.savings := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact w.transfer hi
  have le := card_le_card (union_subset (show P.savings ∩ range d ⊆ P.savings from inter_subset_left) v)
  rwa [card_union_of_disjoint dis,slide_size] at le
end Reroute
end CycleLengths.Shorten
