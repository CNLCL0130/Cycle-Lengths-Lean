import CycleLengths.Thresholds
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G (n+1)} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

variable {p q : ℕ → ℕ}

variable {F : C.Forest} {A B : Row}

theorem marked_estimates : MarkedEstimates.{v} := by
  intro d dp m
  obtain ⟨r,N₀,rp,v⟩ := thresholds.{v} m d dp
  refine ⟨r,N₀,rp,?_⟩
  intro V _ G n _ high C F z M B s o zm cnt cap
  cases n with
  | zero => have := C.pos;omega
  | succ n =>
    obtain ⟨big,len,applyChange⟩ := v n high
    let A := F.centres \ (M ∪ B)
    have dis : Disjoint A M := disjoint_left.mpr (fun _ h k =>
      (mem_sdiff.mp h).2 (mem_union_left _ k))
    have hz := mem_range.mp (mem_filter.mp (s zm)).1
    have bound (i) (hi : i ∈ A) : F.size i ≤ (n+1)/r := by
      obtain ⟨c,e⟩ := mem_sdiff.mp hi
      exact cap i c (fun h => e (mem_union_left _ h)) (fun h => e (mem_union_right _ h))
    obtain ⟨f,w⟩ := Stars.orient F (fun _ _ h => ⟨h.1.symm,h.2.symm⟩)
    obtain ⟨stay,sk⟩ := relabel_arrows hz w A
    have m' := relabel_marked (F:=F) hz zm dis cnt
    obtain ⟨t,a,N,E,Y,h,j,l,g,rule,change⟩ := applyChange (line C hz)
      (relabel n z (F.zone A)) (relabel n z M) (relabel n z (F.leaves M)) (pointTo n z f)
      (relabel_sub _ _ _) stay (relabel_cap hz w bound) sk (relabel_sub _ _ _)
      m'.count m'.leaves m'.dis
    have out := marked_cut dp big len (line_closes C hz) m' rule change
      (marking_mass hz s o) (relabel_first hz zm s)
    rwa [relabel_size hz (s.trans (filter_subset _ _))] at out
end CycleLengths.Cutting
