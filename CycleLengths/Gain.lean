import CycleLengths.Walks
namespace CycleLengths
open SimpleGraph Finset
namespace Route
variable {V : Type*} {G : SimpleGraph V} {v : ℕ → V} {a b : ℕ}
theorem replaceAny {ι : Type*} [DecidableEq ι] (A : Finset ι) (l r w : ι → ℕ)
    (ab : a ≤ b) (adj : ∀ i, a ≤ i → i < b → G.Adj (v i) (v (i+1)))
    (bd : ∀ i ∈ A, a ≤ l i ∧ r i ≤ b)
    (len : ∀ i ∈ A, r i = l i + w i + 1)
    (ch : ∀ i ∈ A, G.Adj (v (l i)) (v (r i))) (pack : Pack l r A) :
    ∃ k, a + k + (∑ i ∈ A, w i) = b ∧ Route G v a b k := by
  induction A using Finset.strongInductionOn generalizing a with
  | _ A ih =>
    by_cases hn : A.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨b-a,by simp; omega,straight ab adj⟩
    obtain ⟨i,hi,hm⟩ := exists_min_image A l hn
    obtain ⟨al,rb⟩ := bd i hi
    have ir := len i hi
    have next : ∀ j ∈ A.erase i, r i ≤ l j ∧ r j ≤ b := by
      intro j hj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      have := hm j hj
      have := len j hj
      have := pack i hi j hj ne.symm
      exact ⟨by omega,(bd j hj).2⟩
    obtain ⟨k,hk,q⟩ := ih (A.erase i) (erase_ssubset hi) rb
      (fun j h => adj j (by omega)) next (fun j h => len j (mem_erase.mp h).2)
      (fun j h => ch j (mem_erase.mp h).2)
      (fun j h t g => pack j (mem_erase.mp h).2 t (mem_erase.mp g).2)
    have u : Route G v a (l i) (l i-a) := straight al (fun j h t => adj j h (by omega))
    exact ⟨_,by rw [← sum_erase_add A w hi]; omega,u.append (.step (by omega) (ch i hi) q)⟩
end Route
variable {ι : Type*} [DecidableEq ι]
theorem any_cover (S : Finset ι) (l r w : ι → ℕ)
    (hw : ∀ i ∈ S, r i = l i + w i + 1) (hp : ∀ i ∈ S, 0 < w i) :
    ∃ A ⊆ S, Pack l r A ∧ #(S.biUnion (closedArc l r)) ≤ 4 * ∑ i ∈ A, w i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨∅,by simp,by simp [Pack],by simp⟩
    obtain ⟨a,ha,hl⟩ := exists_min_image S l hn
    obtain ⟨b,hb,hr⟩ := exists_max_image S r hn
    by_cases hc : Ioo (l a) (r b) ⊆ S.biUnion (inside l r)
    · obtain ⟨A,sa,B,sb,pa,pb,h⟩ := two_cover S l r (fun i hi => by have := hw i hi; omega)
      have aux (T : Finset ι) (s : T ⊆ S) :
          #(T.biUnion (inside l r)) ≤ ∑ i ∈ T, w i := by
        apply card_biUnion_le.trans
        apply sum_le_sum
        intro i hi
        rw [inside,Nat.card_Ioo,hw i (s hi)]
        omega
      have u := ((card_le_card hc).trans (card_le_card h)).trans (card_union_le _ _)
      rw [Nat.card_Ioo] at u
      have bound : S.biUnion (closedArc l r) ⊆ Icc (l a) (r b) := by
        intro x hx
        obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
        exact mem_Icc.mpr ⟨(hl i hi).trans h₁,h₂.trans (hr i hi)⟩
      have count := card_le_card bound
      rw [Nat.card_Icc] at count
      have := hw a ha
      have := hp a ha
      have := hr a ha
      have := aux A sa
      have := aux B sb
      by_cases e : ∑ i ∈ B, w i ≤ ∑ i ∈ A, w i
      · exact ⟨A,sa,pa,by omega⟩
      exact ⟨B,sb,pb,by omega⟩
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
      by rw [sum_union dis]; have := union_bound (closedArc l r) cv; omega⟩
end CycleLengths
