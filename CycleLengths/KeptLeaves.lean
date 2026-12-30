import CycleLengths.CountCuts
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G n} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

variable {p q : ℕ → ℕ}

structure OnPath (Q : Segment G n) (T M P : Row) (q : ℕ → ℕ) (m : ℕ) : Prop where
  dis : Disjoint T P
  leaves : P ⊆ range (n+1)
  fresh : 0 ∉ P
  count : #M ≤ m
  root : ∀ i ∈ P, q i ∈ M
  links : ∀ i ∈ P, G.Adj (Q.v i) (Q.v (q i))

def rest (P : Row) (N : List ℕ) := P ∩ N.toFinset

lemma root_pos (e : Reroute Q N) : pos N 0=0 := by
  have := pos_entry e.simple e.strip.long
  rwa [e.strip.start] at this

lemma seats_of_change (v : Change Q T M P f d t a N E Y h j l g)
    (o : OnPath Q T M P q m) :
    Seats v.path.path Y (rest P N) (pos N) (pos N ∘ q) m ∧
      ∀ i ∈ rest P N, pos N i ≠ 0 := by
  have mem {i} (x : i ∈ rest P N) : i ∈ N := List.mem_toFinset.mp (mem_inter.mp x).2
  have center {i} (x : i ∈ rest P N) : q i ∈ N :=
    List.mem_toFinset.mp (v.centers (o.root _ (mem_inter.mp x).1))
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun _ x _ y => (List.idxOf_inj (mem x) (mem y)).mp
  · have sub : (rest P N).image q ⊆ M := by
      intro i hi
      obtain ⟨i,x,rfl⟩ := mem_image.mp hi
      exact o.root _ (mem_inter.mp x).1
    rw [← image_image];exact card_image_le.trans ((card_le_card sub).trans o.count)
  · intro i hi
    have := pos_lt (mem hi)
    have := pos_lt (center hi)
    simp only [Function.comp_apply];omega
  · intro i hi h
    have g := (v.counted _ h).2.2
    rw [read_pos (mem hi)] at g
    exact disjoint_left.mp o.dis g (mem_inter.mp hi).1
  · intro i hi
    change G.Adj (Q.v (entry N (pos N i))) (Q.v (entry N (pos N (q i))))
    rw [read_pos (mem hi),read_pos (center hi)]
    exact o.links _ (mem_inter.mp hi).1
  intro i hi x
  have e := read_pos (mem hi)
  rw [x,v.path.strip.start] at e
  exact o.fresh (e ▸ (mem_inter.mp hi).1)

lemma root_bound (v : Change Q T M P f d t a N E Y h j l g)
    (o : OnPath Q T M P q m) :
    #(rootSet P q) ≤ #(rootSet (rest P N) (pos N ∘ q))+#(dropped n N) := by
  have sub : rootSet P q ⊆ rootSet (rest P N) (pos N ∘ q) ∪ dropped n N := by
    intro i hi
    obtain ⟨b,e⟩ := mem_filter.mp hi
    by_cases x : i ∈ N.toFinset
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_inter.mpr ⟨b,x⟩,by rw [Function.comp_apply,e,root_pos v.path]⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨o.leaves b,x⟩)
  exact (card_le_card sub).trans (card_union_le _ _)
end CycleLengths.Cutting
