import CycleLengths.Change
import CycleLengths.Transfer
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G n} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

def Closes (Q : Segment G n) := G.Adj (Q.v 0) (Q.v n)
variable [Fintype V]

noncomputable def small (G : SimpleGraph V) [Fintype V] (m : ℕ) := #(spectrum G ∩ range (m+1))
noncomputable def large (G : SimpleGraph V) [Fintype V] (m : ℕ) := #(spectrum G \ range (m+1))

lemma total (m : ℕ) : large G m+small G m=#(spectrum G) :=
  card_sdiff_add_card_inter _ _

lemma Closes.spectrum (o : Closes Q) (s : i ∈ Q.savings) (e : i+2 ≤ n) :
    n+1-i ∈ CycleLengths.spectrum G := by
  classical
  obtain ⟨_,k,h,p,v,w,_⟩ := mem_filter.mp s
  rw [mem_spectrum,show n+1-i=p.length+1 by omega]
  exact close v o (by omega)

lemma Closes.count (o : Closes Q) : #Q.savings ≤ small G (n+1)+1 := by
  classical
  have sub : #(Q.savings.erase (n-1)) ≤ small G (n+1) := by
    apply card_le_card_of_injOn (fun i => n+1-i)
    · intro i hi
      obtain ⟨a,s⟩ := mem_erase.mp hi
      obtain ⟨_,k,h,p,_,w,_⟩ := mem_filter.mp s
      have e : 0<p.length := by
        by_contra! r
        have y := p.getVert_length
        rw [show p.length=0 by omega,Walk.getVert_zero] at y
        exact (show G.Adj (Q.v 0) (Q.v n) from o).ne y
      exact mem_inter.mpr ⟨o.spectrum s (by omega),mem_range.mpr (by omega)⟩
    intro i hi j hj e
    have := mem_range.mp (mem_filter.mp (mem_erase.mp hi).2).1
    have := mem_range.mp (mem_filter.mp (mem_erase.mp hj).2).1
    dsimp at e;omega
  by_cases s : n-1 ∈ Q.savings
  · rw [card_erase_of_mem s] at sub;omega
  rw [erase_eq_of_not_mem s] at sub;omega

lemma Closes.long (o : Closes Q) (sz : 2 ≤ m) (len : u+m=n+1) :
    #(Q.savings ∩ range u) ≤ large G m := by
  apply card_le_card_of_injOn (fun i => n+1-i)
  · intro i hi
    obtain ⟨s,a⟩ := mem_inter.mp hi
    have := mem_range.mp a
    exact mem_sdiff.mpr ⟨o.spectrum s (by omega),fun h => by have := mem_range.mp h;omega⟩
  intro i hi j hj e
  have := mem_range.mp (mem_inter.mp hi).2
  have := mem_range.mp (mem_inter.mp hj).2
  dsimp at e;omega

omit [Fintype V] in
lemma Closes.path (o : Closes Q) (v : Reroute Q N) : Closes v.path := by
  unfold Closes;rw [v.start,v.finish];exact o

lemma more_cycles (v : Change Q T M P f d t a N E Y h j l g) (o : Closes Q)
    (sz : 2 ≤ N.length) :
    #(dropped n N) ≤ 2*large G N.length+(n+1)/d :=
  v.more.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (o.long sz v.path.size)) _)
end CycleLengths.Cutting
