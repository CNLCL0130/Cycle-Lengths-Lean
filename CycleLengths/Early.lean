import CycleLengths.Reserve
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh Raise
variable {V : Type*} {G : SimpleGraph V} {n j y q B x p a b l N k m M D L e K : ℕ}
  {P : Segment G n} {I F J : Row} {A : ℕ → ℕ} {E : ℕ → Row} {β : ℚ}

lemma MarkedCell.hit (h : P.MarkedCell k m M D L e K β l N J I E)
    (hj : j ∈ I) (le : l ≤ a) (lt : a+inset N k ≤ l+N) :
    ∃ p ∈ Ico a (a+inset N k), p ∈ J ∩ E j := by
  letI : NeZero M := ⟨h.param.plan.cfg.mp.ne'⟩
  have u := h.param
  have kp := u.kp
  have kp' : 0<k := by omega
  have c : #J=N := by rw [h.cell,Nat.card_Ico];omega
  have pos : 0<#J := by have := u.plan.kp.trans_le (by
    have v := h.big;unfold cutoff at v;omega : K ≤ N);omega
  have g := common (X:=E j) pos kp' (by rw [c];exact h.rich j hj)
  have be := u.plan.cfg.be
  have high := u.high
  have cap : k ≤ refinement K L := by
    have lp : k ≤ L := by
      rw [u.lambda]
      exact Nat.le_mul_of_pos_left _ (by have := u.mp;omega)
    exact lp.trans ((show L ≤ 2*L by omega).trans
      (Nat.le_mul_of_pos_left _ (by have := u.plan.kp;omega)))
  let R := Ico a (a+inset N k)
  have sub : R ⊆ J := by rw [h.cell];exact Ico_subset_Ico le lt
  have size : #J ≤ refinement K L*#R := by
    rw [c,show #R=inset N k by unfold R;rw [Nat.card_Ico];omega]
    exact (inset_spec kp' N).1.trans (Nat.mul_le_mul_right _ cap)
  have v := (abs_le.mp ((h.clean j hj).all u.plan.cfg.mp be.le R sub ⟨_,_,rfl⟩ size)).1
  have p : 0 < mean (E j) R := by linarith
  have ne : (R ∩ E j).Nonempty := by
    by_contra e'
    rw [mean_eq,not_nonempty_iff_eq_empty.mp e',card_empty,Nat.cast_zero,zero_div] at p
    exact lt_irrefl _ p
  obtain ⟨r,hr⟩ := ne
  obtain ⟨a',b'⟩ := mem_inter.mp hr
  exact ⟨r,a',mem_inter.mpr ⟨sub a',b'⟩⟩

lemma Reserve.early (r : P.Reserve F A B) (s : P.Suffix I y j q)
    (edge : G.Adj (P.v p) (P.v j)) (px : p < x) (xy : x ≤ y)
    (room : y ≤ p+A p) (qn : q+y ≤ n) :
    #(Ico x y ∩ F) ≤ Budget.credit P.savings (Ico (startPos n q y A) (startPos n q x A)) + 7*B := by
  let v := n-q-p-1
  have yn := s.start.trans s.last
  have l := r.growth px.le (xy.trans yn)
  have a := r.step x y xy yn
  have b := r.mono (px.le.trans xy)
  obtain ⟨E,sz,h⟩ := r.fill p (by omega)
  have w : Budget.err P.savings (Ico (startPos n q y A) (startPos n q x A)) ≤ #E+B := by
    refine one_parity (base:=v) (limit:=A p) ?_ ?_ ?_
    · unfold startPos v;omega
    · unfold startPos v;omega
    intro t ht par hm
    exact s.save_at (by omega) (h t ht par hm) edge (by unfold v;omega)
  unfold Budget.credit
  rw [Nat.card_Ico]
  unfold startPos at *
  omega

lemma middle_mass (F : Row) (l N t : ℕ) :
    #(Ico l (l+N) ∩ F) ≤ #(Ico (l+t) (l+N-t) ∩ F)+2*t := by
  let H := Ico (l+t) (l+N-t)
  let R := Ico l (l+N)
  have sub : R ∩ F ⊆ (H ∩ F) ∪ (R \ H) := by
    intro i hi
    simp only [mem_inter,mem_union,mem_sdiff] at *
    tauto
  have v := (card_le_card sub).trans (card_union_le _ _)
  have w : #(R \ H) ≤ 2*t := Budget.crop.trans (by omega)
  exact v.trans (Nat.add_le_add_left w _)
end CycleLengths.Segment
