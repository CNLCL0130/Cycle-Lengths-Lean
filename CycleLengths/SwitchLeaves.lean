import CycleLengths.TurnScheme
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G n} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

variable {p q : ℕ → ℕ}

def rootSet (W : Row) (q : ℕ → ℕ) := W.filter (fun i => q i=0)

lemma Seats.turn (v : Seats Q Y W p q m) (o : Closes Q) (s : Y ⊆ range (n+1)) :
    Seats (Cutting.turn o) (moved n Y) W (move n ∘ p) (move n ∘ q) m := by
  constructor
  · exact fun i h j a e => v.unique h a (move_inj (v.bounds _ h).1 (v.bounds _ a).1 e)
  · rw [← image_image];exact card_image_le.trans v.count
  · exact fun _ h => ⟨move_le (v.bounds _ h).1,move_le (v.bounds _ h).2⟩
  · intro i h u
    obtain ⟨j,g,e⟩ := mem_image.mp u
    have b := move_inj (Nat.le_of_lt_succ (mem_range.mp (s g))) (v.bounds _ h).1 e
    exact v.skip _ h (b ▸ g)
  intro i h
  obtain ⟨a,b⟩ := v.bounds _ h
  simp only [Function.comp_apply,turn_read o a,turn_read o b]
  exact v.adj _ h

lemma Seats.divide (v : Seats Q Y W p q m) :
    #(front W p q)+#(front W q p)=#W := by
  have e : front W q p=W \ front W p q := by
    ext i
    by_cases a : i ∈ W
    · have ne : p i ≠ q i := fun h => (v.adj _ a).ne (congrArg Q.v h)
      simp only [front,mem_sdiff,mem_filter,a,true_and];omega
    simp [front,a]
  rw [e,add_comm]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

lemma Seats.swing (v : Seats Q Y W p q m) (o : Closes Q) (s : Y ⊆ range (n+1))
    (nz : ∀ i ∈ W, p i ≠ 0) :
    let R := #(front W p q)
    let L := #(front W (move n ∘ q) (move n ∘ p))
    let b := #(rootSet W q)
    #(front W (move n ∘ p) (move n ∘ q))=R+b ∧ #(front W q p)=L+b ∧ #W=R+L+b := by
  have e : front W (move n ∘ p) (move n ∘ q)=front W p q ∪ rootSet W q := by
    ext i
    by_cases a : i ∈ W
    · have u := nz i a
      have := v.bounds i a
      simp only [front,mem_union,rootSet,mem_filter,a,true_and,Function.comp_apply,
        move,if_neg u]
      split <;> omega
    simp [front,rootSet,a]
  have d : Disjoint (front W p q) (rootSet W q) := by
    apply disjoint_left.mpr
    intro i h u
    have := (mem_filter.mp h).2
    have := (mem_filter.mp u).2
    omega
  have b := (v.turn o s).divide
  rw [e,card_union_of_disjoint d] at b
  have := v.divide
  dsimp only
  rw [e,card_union_of_disjoint d]
  omega
end CycleLengths.Cutting
