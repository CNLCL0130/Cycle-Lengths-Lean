import CycleLengths.Seam
namespace CycleLengths.Arrangement
open Finset Mesh Shorten SimpleGraph
variable {X : Type*} {G : SimpleGraph X} {n x y a b c d e k g h i j : ℕ} {P : Segment G n}
    {L M A B C D E I J K N : List ℕ} {W U : Row}

lemma section_strip (v : Reroute P L) (l : i ≤ j) (u : j<L.length) :
    Strip P (entry L i) (entry L j) (sectionAt L i (j+1)) := by
  refine ⟨section_head _ (by omega),section_last _ l,?_⟩
  have eq : sectionAt L 0 i ++ sectionAt L i (j+1) ++ sectionAt L (j+1) L.length=L := by
    rw [section_join _ (Nat.zero_le _) (by omega),section_join _ (Nat.zero_le _) u,section_all]
  have z := v.strip.links
  rw [← eq] at z
  exact (List.chain'_append.mp (List.chain'_append.mp z).1).2.1

lemma lead (v : Reroute P L) (h : a ∈ L) :
    Strip P 0 a (sectionAt L 0 (pos L a+1)) := by
  have z := section_strip v (Nat.zero_le _) (pos_lt h)
  rw [v.strip.start,read_pos h] at z
  exact z

lemma trail (v : Reroute P L) (h : a ∈ L) :
    Strip P a n (sectionAt L (pos L a) L.length) := by
  have t := pos_lt h
  have z := section_strip v (show pos L a ≤ L.length-1 by omega) (by omega)
  rw [v.strip.finish,read_pos h,show L.length-1+1=L.length by omega] at z
  exact z

lemma link_part (v : Reroute P L) (x : a ∈ L) (y : b ∈ L) (l : pos L a<pos L b) :
    Strip P a b (sectionAt L (pos L a) (pos L b+1)) := by
  have z := section_strip v l.le (pos_lt y)
  rw [read_pos x,read_pos y] at z
  exact z

theorem lead_switch (v : Reroute P L) (u : Cut W L a b) (t : Cut W L c d)
    (l : pos L b<pos L c) (p : G.Adj (P.v a) (P.v c)) (q : G.Adj (P.v b) (P.v d)) :
    ∃ M, Reroute P M ∧ Remains W L M ∧ Touch M b d := by
  let A := sectionAt L 0 (pos L a+1)
  let B := sectionAt L (pos L b) (pos L c+1)
  let C := sectionAt L (pos L d) L.length
  let I := gapAt L a b
  let J := gapAt L c d
  let M := A++B.reverse++C
  have s : Strip P 0 a A := lead v u.first
  have z : Strip P b c B := link_part v u.last t.first l
  have r : Strip P d n C := trail v t.last
  have eq : A++I++B++J++C=L := by
    unfold A B C I J gapAt
    rw [section_join _ (Nat.zero_le _) u.lt,section_join _ (Nat.zero_le _) (by omega),
      section_join _ (Nat.zero_le _) t.lt,section_join _ (Nat.zero_le _) (pos_lt t.last).le,section_all]
  have perm : L.Perm (M++(I++J)) := by
    rw [← eq]
    apply Multiset.coe_eq_coe.mp
    simp only [M,← Multiset.coe_add,Multiset.coe_reverse,add_assoc,add_comm,add_left_comm]
  have live : Shorten.inside W (I++J) := fun _ h => (List.mem_append.mp h).elim
    (u.hidden _) (t.hidden _)
  refine ⟨M,Reroute.permuted v perm ((s.connect p z.rev).connect q r),
    ⟨keep_of_perm perm live,?_⟩,touch_seam (by rw [List.getLast?_append,z.rev.last];rfl) r.first⟩
  intro x y hx hy f m
  simp only [M,missingEdge,List.chain'_append] at m
  obtain ⟨⟨m₁,m₂,_⟩,m₃,_⟩ := m
  apply f
  rw [← eq]
  exact miss_skip (miss_skip m₁ (missingEdge.reverse m₂) s.last z.first u.hidden u.endpt hx hy)
    m₃ (by rw [List.getLast?_append,z.last];rfl) r.first t.hidden t.endpt hx hy
end CycleLengths.Arrangement
