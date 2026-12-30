import CycleLengths.SwitchTwo
namespace CycleLengths.Shorten
open Finset SimpleGraph Mesh
variable {V : Type*} {G : SimpleGraph V} {n a b c d e f g h : ℕ} {P : Segment G n}
  {p q : Bool} {A B C D M : List ℕ}

/-- Increasing order is true. For two increasing types the earlier outside
chord goes to the third interval. The other cases use the second interval. -/
def Fixed (P : Segment G n) (p q : Bool) (a d e f g h : ℕ) :=
  if p && q then G.Adj (P.v a) (P.v g) ∧ G.Adj (P.v d) (P.v f)
  else G.Adj (P.v a) (P.v (if p then e else f)) ∧ G.Adj (P.v d) (P.v (if q then h else g))

def middleY (p q : Bool) (e f : ℕ) := if p && !q then f else e
def middleZ (p q : Bool) (g h : ℕ) := if !p && q then g else h

def arrange (p q : Bool) (A B C D M : List ℕ) :=
  match p,q with
  | false,false => A++C++B++M++D
  | false,true => A++C++M.reverse++B.reverse++D
  | true,false => A++B.reverse++C.reverse++M++D
  | true,true => A++C.reverse++B++M++D

lemma arrange_perm (p q : Bool) (A B C D M : List ℕ) :
    (arrange p q A B C D M).Perm (A++M++B++C++D) := by
  apply Multiset.coe_eq_coe.mp
  cases p <;> cases q <;> simp only [arrange,← Multiset.coe_add,Multiset.coe_reverse] <;> simp only [add_assoc,add_comm,add_left_comm]

theorem connect_four (u : Strip P 0 a A) (v : Strip P d e B) (w : Strip P f g C)
    (t : Strip P h n D) (z : Fixed P p q a d e f g h)
    (m : Pass P (middleY p q e f) (middleZ p q g h) M) :
    Strip P 0 n (arrange p q A B C D M) := by
  cases p <;> cases q <;> simp only [Fixed,middleY,middleZ,Bool.not_false,Bool.not_true,
    Bool.true_and,Bool.false_and,Bool.false_eq_true,if_false,if_true] at z m
  · exact ((u.connect z.1 w).connect z.2.symm v).insertPass m t
  · exact ((u.connect z.1 w).insertPass m.rev v.rev).connect z.2 t
  · exact ((u.connect z.1 v.rev).connect z.2 w.rev).insertPass m t
  exact ((u.connect z.1 w.rev).connect z.2.symm v).insertPass m t

def state4 (p q : Bool) (n a d e f g h : ℕ) (M : List ℕ) :=
  arrange p q (block 0 a) (block d e) (block f g) (block h n) M

lemma perm_four (p q : Bool) (n a d e f g h : ℕ) {L : List ℕ} (perm : M.Perm L) :
    (state4 p q n a d e f g h M).Perm (block 0 a++L++block d e++block f g++block h n) := by
  apply (arrange_perm _ _ _ _ _ _ _).trans
  exact (((perm.append_left _).append_right _).append_right _).append_right _

structure OrderedEight (n a b c d e f g h : ℕ) : Prop where
  chain : a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<g ∧ g<h ∧ h ≤ n

lemma OrderedEight.clean (o : OrderedEight n a b c d e f g h) :
    Clean 0 n (block 0 a++block b c++block d e++block f g++block h n) := by
  obtain ⟨ab,bc,cd,de,ef,fg,gh,hn⟩ := o.chain
  have v := (clean_block (Nat.zero_le a)).next (clean_block bc.le) ab (Nat.zero_le _) bc.le
  have w := v.next (clean_block de.le) cd (Nat.zero_le _) de.le
  exact (w.next (clean_block fg.le) ef (Nat.zero_le _) fg.le).next (clean_block hn) gh (Nat.zero_le _) hn

theorem switch_four (o : OrderedEight n a b c d e f g h)
    (z : Fixed P p q a d e f g h) (m : Pass P (middleY p q e f) (middleZ p q g h) M)
    (perm : M.Perm (block b c)) :
    Reroute P (state4 p q n a d e f g h M) := by
  have := o.chain
  apply (o.clean.permute (perm_four p q _ _ _ _ _ _ _ perm)).route
  exact connect_four (straight P (Nat.zero_le _) (by omega)) (straight P (by omega) (by omega))
    (straight P (by omega) (by omega)) (straight P (by omega) le_rfl) z m

lemma dropped_four (p q : Bool) (o : OrderedEight n a b c d e f g h)
    (perm : M.Perm (block b c)) :
    dropped n (state4 p q n a d e f g h M) = Ioo a b ∪ Ioo c d ∪ Ioo e f ∪ Ioo g h := by
  obtain ⟨ab,bc,cd,de,ef,fg,gh,hn⟩ := o.chain
  ext x
  rw [dropped,mem_sdiff,List.mem_toFinset,(perm_four p q n a d e f g h perm).mem_iff]
  simp only [mem_range,List.mem_append,block_mem (Nat.zero_le _),block_mem bc.le,
    block_mem de.le,block_mem fg.le,block_mem hn,mem_union,mem_Ioo]
  omega

lemma count_four (o : OrderedEight n a b c d e f g h) (z : Fixed P p q a d e f g h)
    (m : Pass P (middleY p q e f) (middleZ p q g h) M)
    (perm : M.Perm (block b c)) :
    #(dropped n (state4 p q n a d e f g h M))=b-a-1+(d-c-1)+(f-e-1)+(h-g-1) := by
  have s := (switch_four o z m perm).size
  rw [(perm_four p q n a d e f g h perm).length_eq] at s
  simp only [List.length_append,block_length] at s
  have := o.chain
  omega
end CycleLengths.Shorten
