import CycleLengths.LeadSwitch
namespace CycleLengths.Arrangement
open Finset Mesh Shorten SimpleGraph
variable {X : Type*} {G : SimpleGraph X} {n x y a b c d e k g h i j : ℕ} {P : Segment G n}
    {L M A B C D E I J K N : List ℕ} {W U : Row}

theorem weave (v : Reroute P L)
    (u : Cut W L a b) (t : Cut W L c d) (r : Cut W L e k) (w : Cut W L g h)
    (l : pos L b<pos L c) (m : pos L d<pos L e) (o : pos L k<pos L g)
    (p : G.Adj (P.v a) (P.v k)) (q : G.Adj (P.v b) (P.v e))
    (s : G.Adj (P.v c) (P.v h)) (z : G.Adj (P.v d) (P.v g)) :
    ∃ M, Reroute P M ∧ Remains W L M ∧ Touch M b e ∧ Touch M d g := by
  let A := sectionAt L 0 (pos L a+1)
  let B := sectionAt L (pos L b) (pos L c+1)
  let C := sectionAt L (pos L d) (pos L e+1)
  let D := sectionAt L (pos L k) (pos L g+1)
  let E := sectionAt L (pos L h) L.length
  let I := gapAt L a b
  let J := gapAt L c d
  let K := gapAt L e k
  let N := gapAt L g h
  let M := A++D++C++B++E
  have a₀ : Strip P 0 a A := lead v u.first
  have b₀ : Strip P b c B := link_part v u.last t.first l
  have c₀ : Strip P d e C := link_part v t.last r.first m
  have d₀ : Strip P k g D := link_part v r.last w.first o
  have e₀ : Strip P h n E := trail v w.last
  have eq : A++I++B++J++C++K++D++N++E=L := by
    unfold A B C D E I J K N gapAt
    rw [section_join _ (Nat.zero_le _) u.lt,section_join _ (Nat.zero_le _) (by omega),
      section_join _ (Nat.zero_le _) t.lt,section_join _ (Nat.zero_le _) (by omega),
      section_join _ (Nat.zero_le _) r.lt,section_join _ (Nat.zero_le _) (by omega),
      section_join _ (Nat.zero_le _) w.lt,section_join _ (Nat.zero_le _) (pos_lt w.last).le,section_all]
  have perm : L.Perm (M++(I++J++K++N)) := by
    rw [← eq]
    apply Multiset.coe_eq_coe.mp
    simp only [M,← Multiset.coe_add,add_assoc,add_comm,add_left_comm]
  have live : Shorten.inside W (I++J++K++N) := by
    intro i hi
    simp only [List.mem_append] at hi
    exact hi.elim (fun y => y.elim (fun x => x.elim (u.hidden _) (t.hidden _))
      (r.hidden _)) (w.hidden _)
  have ad := a₀.connect p d₀
  have adc := ad.connect z.symm c₀
  refine ⟨M,Reroute.permuted v perm ((adc.connect q.symm b₀).connect s e₀),
    ⟨keep_of_perm perm live,?_⟩,(touch_seam adc.last b₀.first).symm.left E,
    ((touch_seam ad.last c₀.first).symm.left B).left E⟩
  intro i j hi hj f h₁
  simp only [M,missingEdge,List.chain'_append] at h₁
  obtain ⟨⟨⟨⟨ma,md,_⟩,mc,_⟩,mb,_⟩,me,_⟩ := h₁
  apply f
  rw [← eq]
  have u₁ := miss_skip ma mb a₀.last b₀.first u.hidden u.endpt hi hj
  have u₂ := miss_skip u₁ mc (by rw [List.getLast?_append,b₀.last];rfl) c₀.first t.hidden t.endpt hi hj
  have u₃ := miss_skip u₂ md (by rw [List.getLast?_append,c₀.last];rfl) d₀.first r.hidden r.endpt hi hj
  exact miss_skip u₃ me (by rw [List.getLast?_append,d₀.last];rfl) e₀.first w.hidden w.endpt hi hj
end CycleLengths.Arrangement
