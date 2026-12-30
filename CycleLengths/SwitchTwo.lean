import CycleLengths.Reroute
namespace CycleLengths.Shorten
open Finset SimpleGraph Mesh
variable {V : Type*} {G : SimpleGraph V} {n a b c d i j : ℕ} {P : Segment G n} {L M : List ℕ}

def Clean (a b : ℕ) (L : List ℕ) := L.Nodup ∧ ∀ i ∈ L, a ≤ i ∧ i ≤ b

lemma clean_block (l : a ≤ b) : Clean a b (block a b) :=
  ⟨block_nodup _ _,fun _ hi => (block_mem l).mp hi⟩

lemma Clean.next (p : Clean a b L) (q : Clean c d M) (l : b<c) (x : a ≤ b) (y : c ≤ d) :
    Clean a d (L++M) := by
  refine ⟨List.nodup_append.mpr ⟨p.1,q.1,List.disjoint_left.mpr ?_⟩,?_⟩
  · intro w hw hv
    have := p.2 w hw
    have := q.2 w hv;omega
  intro w hw
  rcases List.mem_append.mp hw with h|h
  · have := p.2 _ h;omega
  have := q.2 _ h;omega

lemma Clean.permute (p : Clean a b L) (w : M.Perm L) : Clean a b M :=
  ⟨w.nodup_iff.mpr p.1,fun i hi => p.2 i (w.mem_iff.mp hi)⟩

lemma Clean.route (p : Clean 0 n L) (s : Strip P 0 n L) : Reroute P L :=
  ⟨s,p.1,fun i h => (p.2 i h).2⟩

def state2 (n a b c d : ℕ) := block 0 a ++ (block b c).reverse ++ block d n

theorem switch_two (ab : a<b) (bc : b<c) (cd : c<d) (dn : d ≤ n)
    (x : G.Adj (P.v a) (P.v c)) (y : G.Adj (P.v b) (P.v d)) :
    Reroute P (state2 n a b c d) := by
  have p := clean_block (Nat.zero_le a)
  have q := (clean_block bc.le).permute (List.reverse_perm _)
  have r := (p.next q ab (Nat.zero_le _) bc.le).next (clean_block dn) cd (Nat.zero_le _) dn
  exact r.route (((straight P (Nat.zero_le a) (by omega)).connect x
    (straight P bc.le (by omega)).rev).connect y (straight P dn le_rfl))

lemma dropped_two (ab : a<b) (bc : b<c) (cd : c<d) (dn : d ≤ n) :
    dropped n (state2 n a b c d) = Ioo a b ∪ Ioo c d := by
  ext x
  simp only [dropped,state2,mem_sdiff,mem_range,List.mem_toFinset,List.mem_append,
    List.mem_reverse,block_mem (Nat.zero_le _),block_mem bc.le,block_mem dn,mem_union,mem_Ioo]
  omega

lemma count_two (ab : a<b) (bc : b<c) (cd : c<d) (dn : d ≤ n) :
    #(dropped n (state2 n a b c d)) = b-a-1+(d-c-1) := by
  have dis : Disjoint (Ioo a b) (Ioo c d) := by
    apply disjoint_left.mpr
    intro x hx hy
    have := mem_Ioo.mp hx
    have := mem_Ioo.mp hy;omega
  rw [dropped_two ab bc cd dn,card_union_of_disjoint dis,Nat.card_Ioo,Nat.card_Ioo]

/-- The middle strand excludes its two outside endpoints. -/
def Pass (P : Segment G n) (a b : ℕ) (M : List ℕ) :=
  ∃ i j, G.Adj (P.v a) (P.v i) ∧ Strip P i j M ∧ G.Adj (P.v j) (P.v b)

lemma Pass.rev (v : Pass P a b M) : Pass P b a M.reverse := by
  obtain ⟨i,j,x,p,y⟩ := v
  exact ⟨j,i,y.symm,p.rev,x.symm⟩

lemma Strip.insertPass {T : List ℕ} (l : Strip P i a L) (v : Pass P a b M)
    (r : Strip P b j T) : Strip P i j (L++M++T) := by
  obtain ⟨x,y,u,m,w⟩ := v
  exact (l.connect u m).connect w r

lemma pass_direct (l : b ≤ c) (bd : c ≤ n) (u : G.Adj (P.v a) (P.v b))
    (v : G.Adj (P.v c) (P.v d)) : Pass P a d (block b c) :=
  ⟨_,_,u,straight P l bd,v⟩
end CycleLengths.Shorten
