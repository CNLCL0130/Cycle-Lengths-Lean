import CycleLengths.LinearCover
namespace CycleLengths
open Finset
variable {ι : Type*} [DecidableEq ι]
variable {l r w : ι → ℕ} {S T : Finset ι}

def Award (w : ι → ℕ) (A : Finset ι) (k : ℕ) (exception : Prop) : Prop :=
  k ≤ 5 * (∑ i ∈ A, w i) + #(units w A) ∧ (5 * (∑ i ∈ A, w i) < k → exception)

omit [DecidableEq ι] in
lemma Award.shrink {A : Finset ι} {p q : Prop} {k t : ℕ}
    (a : Award w A k p) (ht : t ≤ k) (hp : p → q) : Award w A t q :=
  ⟨ht.trans a.1, fun h => hp (a.2 (lt_of_lt_of_le h ht))⟩

lemma Award.combine {A B : Finset ι} {p q z : Prop} {k t u : ℕ}
    (a : Award w A k p) (b : Award w B t q) (hd : Disjoint A B)
    (ht : u ≤ k+t) (hp : p → z) (hq : q → z) : Award w (A ∪ B) u z := by
  have un : #(units w (A ∪ B)) = #(units w A) + #(units w B) := by
    unfold units
    rw [filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]
  unfold Award at *
  rw [sum_union hd,un]
  refine ⟨by omega,fun h => ?_⟩
  by_cases he : 5 * (∑ i ∈ A, w i) < k
  · exact hp (a.2 he)
  exact hq (b.2 (by omega))

omit [DecidableEq ι] in
lemma unit_bound (hw : ∀ i ∈ S, 0 < w i) : #(units w S) ≤ ∑ i ∈ S, w i := by
  have hh := sum_le_sum (s := S) (f := fun _ => 1) (g := w) hw
  simpa using (card_filter_le S (fun i => w i = 1)).trans (by simpa using hh)

def Sol (l r w : ι → ℕ) (S : Finset ι) : Prop :=
  ∃ A ⊆ S, Pack l r A ∧ Award w A #(S.biUnion (closedArc l r)) (Fork l w S)

lemma connected_cover (hw : ∀ i ∈ S, r i = l i + 2*w i + 1) (hp : ∀ i ∈ S, 0 < w i)
    {a b : ι} (ha : a ∈ S) (hb : b ∈ S) (hl : ∀ i ∈ S, l a ≤ l i)
    (hr : ∀ i ∈ S, r i ≤ r b)
    (hc : Ioo (l a) (r b) ⊆ S.biUnion (inside l r)) : Sol l r w S := by
  obtain ⟨A,sa,pa,he⟩ := interior_bound S l r w hw
  have f := (card_le_card hc).trans he
  rw [Nat.card_Ioo] at f
  have bound : S.biUnion (closedArc l r) ⊆ Icc (l a) (r b) := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨(hl i hi).trans h₁,h₂.trans (hr i hi)⟩
  have count := card_le_card bound
  rw [Nat.card_Icc] at count
  by_cases big : 2 ≤ ∑ i ∈ A, w i
  · exact ⟨A,sa,pa,by unfold Award; exact ⟨by omega,by intro; exfalso; omega⟩⟩
  by_cases u : ∀ i ∈ S, w i = 1
  case neg =>
    push_neg at u
    obtain ⟨i,hi,ne⟩ := u
    have := hp i hi
    exact ⟨{i},singleton_subset_iff.mpr hi,by simp [Pack],by
      rw [Award,sum_singleton]
      exact ⟨by omega,by intro; exfalso; omega⟩⟩
  have ha' := hw a ha
  have hb' := hw b hb
  have ua := u a ha
  have ub := u b hb
  refine ⟨{a},singleton_subset_iff.mpr ha,by simp [Pack],?_⟩
  have eu : units w {a} = {a} := by ext x; simp [units]; aesop
  rw [Award,eu,sum_singleton,card_singleton,ua]
  exact ⟨by omega, fun g => ⟨a,ha,b,hb,ua,ub,by omega⟩⟩

theorem path_cover (S : Finset ι) (l r w : ι → ℕ)
    (hw : ∀ i ∈ S, r i = l i + 2*w i + 1) (hp : ∀ i ∈ S, 0 < w i) :
    Sol l r w S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨∅,by simp,by simp [Pack],by simp [Award]⟩
    obtain ⟨a,ha,hl⟩ := exists_min_image S l hn
    obtain ⟨b,hb,hr⟩ := exists_max_image S r hn
    by_cases hc : Ioo (l a) (r b) ⊆ S.biUnion (inside l r)
    · exact connected_cover hw hp ha hb hl hr hc
    obtain ⟨x,hx,hno⟩ := not_subset.mp hc
    obtain ⟨ax,xb⟩ := mem_Ioo.mp hx
    let L := S.filter fun i => r i ≤ x
    let R := S.filter fun i => x ≤ l i
    have p : L ⊂ S := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨b,hb,by simp [L,xb]⟩
    have q : R ⊂ S := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨a,ha,by simp [R,ax]⟩
    obtain ⟨A,sa,pa,aa⟩ := ih L p (fun i hi => hw i (p.1 hi)) (fun i hi => hp i (p.1 hi))
    obtain ⟨B,sb,pb,ab⟩ := ih R q (fun i hi => hw i (q.1 hi)) (fun i hi => hp i (q.1 hi))
    have cv : ∀ i ∈ S, i ∈ L ∨ i ∈ R := by
      intro i hi
      by_cases t : r i ≤ x
      · exact .inl (mem_filter.mpr ⟨hi,t⟩)
      right
      refine mem_filter.mpr ⟨hi,?_⟩
      by_contra hn'
      exact hno (mem_biUnion.mpr ⟨i,hi,mem_Ioo.mpr ⟨by omega,by omega⟩⟩)
    have sep : ∀ i ∈ A, ∀ j ∈ B, r i ≤ l j := fun i hi j hj =>
      (mem_filter.mp (sa hi)).2.trans (mem_filter.mp (sb hj)).2
    have dis : Disjoint A B := by
      refine disjoint_left.mpr ?_
      intro i hi hj
      have := sep i hi i hj
      have := hw i (p.1 (sa hi))
      omega
    exact ⟨A ∪ B, union_subset (Subset.trans sa p.1) (Subset.trans sb q.1), pa.glue pb sep,
      aa.combine ab dis (union_bound _ cv) (fun f => f.more p.1) (fun f => f.more q.1)⟩
end CycleLengths
