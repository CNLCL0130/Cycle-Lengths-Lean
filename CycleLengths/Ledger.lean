import CycleLengths.GroupSum
import CycleLengths.SingleBatch
namespace CycleLengths.Budget
open Mesh Finset
variable {F P : Finset Row} {X Y Z V S H : Row} {e h m a b : ℕ} {v : Row → ℕ}

lemma num_union (S : Row) (d : Disjoint X Y) : num S (X ∪ Y) = num S X + num S Y := by
  unfold num
  rw [union_inter_distrib_right,card_union_of_disjoint (d.mono inter_subset_left inter_subset_left)]

lemma num_mono (S : Row) (s : X ⊆ Y) : num S X ≤ num S Y :=
  card_le_card (inter_subset_inter s (Subset.refl _))

structure Ledger (S : Row) (v : Row → ℕ) (e : ℕ) : Prop where
  sub : ∀ X Y : Row, Disjoint X Y → v (X ∪ Y) ≤ v X + v Y
  cost : ∀ X, v X ≤ 4*num S X
  localBound : ∀ X, Interval X → v X+2*credit S X ≤ 6*num S X+e

def portion (S X : Row) (F : Finset Row) := ∑ H ∈ F, credit S (H ∩ X)

lemma Ledger.aggregate (l : Ledger S v e) (f : Family F H) (int : Interval X)
    (fit : ∀ J ∈ F, J ∩ X ⊆ V) :
    v V+2*portion S X F ≤ 6*num S V+#F*e := by
  induction F using Finset.induction_on generalizing V with
  | empty =>
    simp only [portion,sum_empty,card_empty,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    have := l.cost V;omega
  | @insert J F out ih =>
    have g (A) (hA : A ∈ F) : A ∈ insert J F := mem_insert_of_mem hA
    have m := mem_insert_self J F
    have ff : Family F H := ⟨fun _ a => f.sub _ (g _ a),
      fun _ a _ b => f.dis (g _ a) (g _ b),fun _ a => f.int _ (g _ a),
      fun _ a => f.ne _ (g _ a)⟩
    have d (A) (hA : A ∈ F) : Disjoint (A ∩ X) (J ∩ X) :=
      (f.dis (g _ hA) m (ne_of_mem_of_not_mem hA out)).mono inter_subset_left inter_subset_left
    have u := ih ff (V:=V \ (J ∩ X)) fun A hA _ z =>
      mem_sdiff.mpr ⟨fit _ (g _ hA) z,disjoint_left.mp (d _ hA) z⟩
    have t : Interval (J ∩ X) := by
      obtain ⟨a,b,rfl⟩ := f.int _ m
      obtain ⟨c,d,rfl⟩ := int
      exact ⟨_,_,Ico_inter_Ico⟩
    have w := l.localBound _ t
    have q : Disjoint (V \ (J ∩ X)) (J ∩ X) := sdiff_disjoint
    have n := num_union S q
    have z := l.sub _ _ q
    rw [sdiff_union_of_subset (fit _ m)] at n z
    rw [card_insert_of_not_mem out,portion,sum_insert out,Nat.succ_mul (#F) e]
    unfold portion at u
    omega

theorem Ledger.sum (l : Ledger S v e) (f : Family F H) (int : Interval X) :
    v X+2*portion S X F ≤ 6*num S X+#F*e := l.aggregate f int fun _ _ => inter_subset_right

theorem record (sub : Z ⊆ S) (sep : Segment.Separated Z) :
    Ledger S (fun X => 4*num Z X) 10 := by
  refine ⟨fun X Y d => ?_,fun X => ?_,?_⟩
  · rw [num_union _ d,Nat.mul_add]
  · exact Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter (Subset.refl _) sub))
  rintro _ ⟨a,b,rfl⟩
  exact spaced (inter_subset_inter (Subset.refl _) sub) fun x hx y hy =>
    sep x (mem_inter.mp hx).2 y (mem_inter.mp hy).2

def allocate (P : Finset Row) (S X : Row) := ∑ J ∈ P, min #J (4*num S (J ∩ X))

lemma allocate_sub (P : Finset Row) (S : Row) (d : Disjoint X Y) :
    allocate P S (X ∪ Y) ≤ allocate P S X+allocate P S Y := by
  unfold allocate
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro J _
  have u : Disjoint (J ∩ X) (J ∩ Y) := d.mono inter_subset_right inter_subset_right
  rw [inter_union_distrib_left,num_union S u];omega

lemma allocate_cost (f : Family P H) (S X : Row) : allocate P S X ≤ 4*num S X := by
  have d : (P:Set Row).PairwiseDisjoint (fun J => J ∩ X ∩ S) :=
    fun _ a _ b v => (f.dis a b v).mono (inter_subset_left.trans inter_subset_left)
      (inter_subset_left.trans inter_subset_left)
  have sub : P.biUnion (fun J => J ∩ X ∩ S) ⊆ X ∩ S := by
    intro x hx
    obtain ⟨J,_,g⟩ := mem_biUnion.mp hx
    exact inter_subset_inter inter_subset_right (Subset.refl _) g
  have c := card_le_card sub
  rw [card_biUnion d] at c
  apply le_trans _ (Nat.mul_le_mul_left 4 c)
  rw [mul_sum]
  exact sum_le_sum (fun _ _ => min_le_right _ _)

lemma allocate_size (f : Family P H) (sm : ∀ J ∈ P, #J ≤ h) (S : Row)
    (int : Interval X) : allocate P S X ≤ #X+2*h := by
  obtain ⟨a,b,rfl⟩ := int
  let U := Ico (a-h) (b+h)
  have d : (P:Set Row).PairwiseDisjoint (fun J => J ∩ U) :=
    fun _ x _ y v => (f.dis x y v).mono inter_subset_left inter_subset_left
  have sub : P.biUnion (fun J => J ∩ U) ⊆ U := by
    intro x hx
    obtain ⟨J,_,g⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp g).2
  have c := card_le_card sub
  rw [card_biUnion d] at c
  have size : #U ≤ #(Ico a b)+2*h := by rw [Nat.card_Ico,Nat.card_Ico];omega
  apply le_trans _ (c.trans size)
  apply sum_le_sum
  intro J hj
  rcases (J ∩ Ico a b).eq_empty_or_nonempty with e|⟨z,hz⟩
  · simp [e,num]
  have v : J ⊆ U := by
    have m := sm _ hj
    obtain ⟨p,q,rfl⟩ := f.int _ hj
    rw [Nat.card_Ico] at m
    obtain ⟨r,u⟩ := mem_inter.mp hz
    have := mem_Ico.mp r
    have := mem_Ico.mp u
    intro y hy
    have := mem_Ico.mp hy
    exact mem_Ico.mpr (by omega)
  rw [inter_eq_left.mpr v];exact min_le_left _ _

theorem payments (f : Family P H) (sm : ∀ J ∈ P, #J ≤ h) (S : Row) :
    Ledger S (allocate P S) (6+2*h) := by
  refine ⟨fun _ _ => allocate_sub _ _,allocate_cost f S,?_⟩
  intro X int
  have l := allocate_size f sm S int
  have u := allocate_cost f S X
  obtain ⟨a,b,rfl⟩ := int
  have t := surplus S a b
  omega
end CycleLengths.Budget
