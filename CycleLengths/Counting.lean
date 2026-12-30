import CycleLengths.Ledger
namespace CycleLengths
open Mesh Finset SimpleGraph Paired
namespace Budget
variable {F : Finset Row} {Z S : Row} {h m e a b n : ℕ}

lemma join_range (l : a ≤ b) (u : b ≤ n) : Ico a b ∪ Ico b n = Ico a n := by
  ext x
  simp only [mem_Ico,mem_union];omega

lemma sep_range (a b n : ℕ) : Disjoint (Ico a b) (Ico b n) :=
  disjoint_left.mpr fun _ e g => not_le.mpr (mem_Ico.mp e).2 (mem_Ico.mp g).1

lemma split_range (f : Family F (Ico a n)) (l : a ≤ b) (u : b ≤ n) (S : Row) :
    total S F ≤ portion S (Ico a b) F+portion S (Ico b n) F := by
  rw [portion,portion,← sum_add_distrib]
  apply sum_le_sum
  intro H hH
  have d := (sep_range a b n).mono (inter_subset_right (s₁:=H)) (inter_subset_right (s₁:=H))
  have w := split (S:=S) d
  rwa [← inter_union_distrib_left,join_range l u,inter_eq_left.mpr (f.sub _ hH)] at w

lemma num_range (S : Row) (l : a ≤ b) (u : b ≤ n) :
    num S (Ico 0 a)+num S (Ico a b)+num S (Ico b n) ≤ #S := by
  rw [← num_union _ (sep_range 0 a b),join_range (Nat.zero_le _) l,
      ← num_union _ (sep_range 0 b n),join_range (Nat.zero_le _) u]
  exact card_le_card inter_subset_right

theorem overall (l : a ≤ b) (u : b ≤ n) (sub : Z ⊆ Ico a b ∩ S)
    (sep : Segment.Separated Z) (p : Account S b n h m e) (f : Family F (Ico a n)) :
    6*num S (Ico 0 a)+4*#Z+m+2*total S F ≤ 6*#S+e+#F*(16+2*h) ∧
    5*num S (Ico 0 a)+4*#Z+m ≤ 5*#S+e := by
  obtain ⟨P,d,sm,k⟩ := p
  have v : m ≤ allocate P S (Ico b n)+e := by
    unfold allocate
    rw [sum_congr rfl (show ∀ J ∈ P, min #J (4*num S (J ∩ Ico b n))=pay S J from
      fun _ hj => by rw [inter_eq_left.mpr (d.sub _ hj)];rfl)]
    exact k
  have r := (record (sub.trans inter_subset_right) sep).sum f
    (show Interval (Ico a b) from ⟨_,_,rfl⟩)
  have z : num Z (Ico a b)=#Z := by rw [num,inter_eq_right.mpr (sub.trans inter_subset_left)]
  have z₁ : #Z ≤ num S (Ico a b) := card_le_card sub
  have v₁ := allocate_cost d S (Ico b n)
  have t := (payments d sm S).sum f (show Interval (Ico b n) from ⟨_,_,rfl⟩)
  have w := split_range f l u S
  have := num_range S l u
  rw [show 16+2*h=10+(6+2*h) by omega,Nat.mul_add (#F)]
  omega
end Budget

namespace Segment
variable {V : Type*} {G : SimpleGraph V} {n a h b D m e : ℕ} {P : Segment G n}
  {F K Z : Row} {I : Finset (Slice n)} {A : ℕ → ℕ} {f : Slice n → ℕ}

theorem Batch.budget (r : P.Batch I K F b D h A a f Z)
    (sing : P.Singles I K h) (p : Account P.savings (∑ i ∈ I, f i) n h m e)
    {U : Finset Row} (v : Budget.Family U (Ico (A n) n)) :
    let M := (∑ i ∈ I, Slice.count K i)+m
    M+2*Budget.total P.savings U ≤
      6*#P.savings+singleError I h b D+e+#U*(16+2*h) ∧
    M ≤ 5*#P.savings+nu P.chords+singleError I h b D+e := by
  classical
  have top : ∑ i ∈ I, f i ≤ n := Nat.le_of_lt_succ
    (mem_range.mp (mem_filter.mp (glue sing.sep f r.localSave)).1)
  obtain ⟨c,q⟩ := Budget.overall r.order top r.record r.spaced p
    (v.mono (Ico_subset_Ico r.cut le_rfl))
  have := r.count
  have := r.sharp
  dsimp;omega
end Segment
end CycleLengths
