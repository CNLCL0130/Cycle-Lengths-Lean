import CycleLengths.ReplayTwo
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}


def Realized (L : List ℕ) (U X : Row) (H : LinksSet) :=
  ∃ F ⊆ H, #F ≤ 4 ∧ ∃ N, Replay L N U (X.image (entry L)) F

lemma realize_two (l : L.Nodup) (cl : ClearCuts L U M) (v : Licensed L U T f H)
    (ab : a<b) (bc : b<c) (cd : c<d) (dn : d<L.length)
    (u : Disjoint (Icc a b) M) (z : Disjoint (Icc c d) M)
    (ac : UsesArrow T f a c) (bd : UsesArrow T f b d) :
    Realized L U (Ioo a b ∪ Ioo c d) H := by
  let A := sectionAt L 0 (a+1)
  let I := sectionAt L (a+1) b
  let B := sectionAt L b (c+1)
  let J := sectionAt L (c+1) d
  let C := sectionAt L d L.length
  have e : A++I++B++J++C=L := by
    unfold A I B J C
    rw [section_join _ (Nat.zero_le _) ab,section_join _ (Nat.zero_le _) (by omega),
      section_join _ (Nat.zero_le _) cd,section_join _ (Nat.zero_le _) dn.le,section_all]
  have t : TwoFaces A B C (entry L a) (entry L b) (entry L c) (entry L d) :=
    ⟨section_last _ (Nat.zero_le _),section_head _ (by omega),section_last _ bc.le,section_head _ dn⟩
  obtain ⟨x,y,p,q⟩ := v _ _ ac
  obtain ⟨_,_,r,s⟩ := v _ _ bd
  have k := t.replay (by rw [e];exact l : (A++I++B++J++C).Nodup)
    (clear_section cl ab.le (by omega) x u) (clear_section cl cd.le dn y z) p r
  rw [e,List.toFinset_append,sectionToFinset L a b,sectionToFinset L c d,← image_union] at k
  exact ⟨_,insert_subset q (singleton_subset_iff.mpr s),card_le_two.trans (by omega),_,k⟩

lemma perm_selected (n : L.Nodup) (v : L.Perm (A++I)) (w : N.Perm (A++W)) (s : W ⊆ I) :
    N.toFinset=L.toFinset \ (I.toFinset \ W.toFinset) := by
  have d := (List.nodup_append.mp (v.nodup_iff.mp n)).2.2
  ext i
  simp only [mem_sdiff,List.mem_toFinset,v.mem_iff,w.mem_iff,List.mem_append]
  have h : i ∈ A → i ∉ I := fun m => List.disjoint_left.mp d m
  have g : i ∈ W → i ∈ I := fun m => s m
  tauto

theorem replay_four (l : (parts A I B J C K D).Nodup)
    (v : Faces (ports phase a d e k g h) A B C D)
    (o : Exposed U (ports phase a d e k g h) I J K)
    (t : W ⊆ I++J++K)
    (use : ∀ {n E}, F ⊆ E → Reroute (basePath n E) (parts A I B J C K D) →
      Fixed (basePath n E) p q a d e k g h ∧ UsePass (basePath n E) p q e k g h (I++J++K) W) :
    Replay (parts A I B J C K D) (twist phase p q A B C D W) U
      ((I++J++K).toFinset \ W.toFinset) F := by
  refine ⟨perm_selected l (parts_perm _ _ _ _ _ _ _) (twist_perm _ _ _ _ _ _ _ _) t,?_,?_⟩
  · intro n E sub w
    exact install w v (use sub w).1 (use sub w).2
  intro n E L sub w var w'
  obtain ⟨A',B',C',D',rfl,x,y,z,j,k'⟩ := var.parts v o
  refine ⟨_,install w' x (use sub w).1 (use sub w).2,
    y.twist z j k' (.same W) phase p q,?_⟩
  rw [(twist_perm _ _ _ _ _ _ _ _).length_eq,(twist_perm phase p q A B C D W).length_eq]
  simp only [parts,List.length_append]
  omega
end CycleLengths.Shorten
