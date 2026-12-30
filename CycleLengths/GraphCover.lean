import CycleLengths.Walks
open SimpleGraph Finset
namespace CycleLengths
variable {V ι : Type*} {G : SimpleGraph V} {n : ℕ}

theorem fork_cycles (f : ℕ → V) (inj : ∀ i j, i ≤ 5 → j ≤ 5 → f i = f j → i=j)
    (adj : ∀ i, i < 5 → G.Adj (f i) (f (i+1)))
    (c : G.Adj (f 0) (f 3)) (d : G.Adj (f 2) (f 5)) : HasLength G 4 ∧ HasLength G 6 := by
  have t : Route G f 0 3 3 := Route.straight (by decide : 0 ≤ 3) (fun i _ h => adj i (by omega))
  obtain ⟨q,p,e,_⟩ := t.toPath (fun i j _ h _ g => inj i j (by omega) (by omega))
  refine ⟨by simpa [e] using close p c (by omega),?_⟩
  let u := Walk.cons (adj 0 (by decide)) (Walk.cons (adj 1 (by decide))
    (Walk.cons d (Walk.cons (adj 4 (by decide)).symm (Walk.cons (adj 3 (by decide)).symm .nil))))
  have hu : u.IsPath := by
    simp only [u,Walk.cons_isPath_iff, Walk.IsPath.nil,Walk.support_cons,Walk.support_nil,
      List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,true_and,and_true]
    repeat' constructor
    all_goals intro h; have := inj _ _ (by decide) (by decide) h; omega
  exact close hu c (by simp [u])

theorem lemma3_1_path [DecidableEq ι] {N : ℕ} (f : ℕ → V)
    (inj : ∀ i j, i ≤ N → j ≤ N → f i = f j → i=j)
    (adj : ∀ i, i < N → G.Adj (f i) (f (i+1)))
    (S : Finset ι) (l r w : ι → ℕ) (bd : ∀ i ∈ S, r i ≤ N)
    (hw : ∀ i ∈ S, r i = l i + 2*w i + 1) (hp : ∀ i ∈ S, 0 < w i)
    (ch : ∀ i ∈ S, G.Adj (f (l i)) (f (r i))) :
    ∃ A ⊆ S, Pack l r A ∧
      Award w A #(S.biUnion (closedArc l r)) (HasLength G 4 ∧ HasLength G 6) ∧
      5 * (∑ i ∈ A, w i) + #(units w A) ≤ 6 * ∑ i ∈ A, w i := by
  obtain ⟨A,sa,pa,b⟩ := path_cover S l r w hw hp
  have u := unit_bound (S := A) (w := w) (fun i hi => hp i (sa hi))
  refine ⟨A,sa,pa,b.shrink le_rfl ?_,by omega⟩
  rintro ⟨i,hi,j,hj,ui,uj,e⟩
  have c := ch i hi
  have d := ch j hj
  have t := hw i hi
  have v := hw j hj
  have m := bd j hj
  rw [show r i = l i + 3 by omega] at c
  rw [e,show r j = l i + 5 by omega] at d
  apply fork_cycles (fun x => f (l i + x)) _ _ c d
  · intro a b ha hb h
    have := inj (l i+a) (l i+b) (by omega) (by omega) h
    omega
  · intro a ha
    exact adj _ (by omega)

namespace RingOrder
variable (C : RingOrder G n)

def Chord (s len : ℕ) := G.Adj (C.v s) (C.atP s len)

theorem lemma3_1_cycle [DecidableEq ι] (S : Finset ι) (s w : ι → ℕ)
    (hs : ∀ i ∈ S, s i < n) (hw : ∀ i ∈ S, 5 * (2*w i+1) ≤ n)
    (hp : ∀ i ∈ S, 0 < w i) (ch : ∀ i ∈ S, C.Chord (s i) (2*w i+1)) :
    ∃ A ⊆ S, CPacks n s w A ∧
      Award w A #(S.biUnion (cVert n s w)) (HasLength G 4 ∧ HasLength G 6) ∧
      5 * (∑ i ∈ A, w i) + #(units w A) ≤ 6 * ∑ i ∈ A, w i := by
  have pos := C.pos
  obtain ⟨A,sa,pa,b⟩ := cycle_cover n S s w (by omega) hs hw hp
  have u := unit_bound (S := A) (w := w) (fun i hi => hp i (sa hi))
  refine ⟨A,sa,pa,b.shrink le_rfl ?_,by omega⟩
  rintro ⟨i,hi,j,hj,ui,uj,e⟩
  have c := ch i hi
  have d := ch j hj
  have t := hw i hi
  have v := hs i hi
  rw [ui] at c
  rw [uj,e] at d
  apply fork_cycles (C.atP (s i)) (fun a b ha hb => C.distinct v (by omega) (by omega))
      (fun i _ => C.along _ i)
  · simpa [atP,rot,Nat.mod_eq_of_lt v] using (show G.Adj (C.v (s i)) (C.atP (s i) 3) from c)
  change G.Adj (C.atP (s i) 2) (C.atP (rot n (s i) 2) 3) at d
  simpa only [atP,rot,Nat.mod_add_mod,Nat.add_assoc] using d

lemma inject_tail {p i j : ℕ} (hp : p < n) (hi : 0 < i) (hi' : i ≤ n) (hj : 0 < j)
    (hj' : j ≤ n) (h : C.atP p i = C.atP p j) : i=j := by
  have e (a : ℕ) (ha : a ≤ n) : C.atP p a = C.atP p (if a=n then 0 else a) := by
    split
    · subst a; exact (C.periodic p).symm
    rfl
  rw [e i hi',e j hj'] at h
  have := C.distinct hp (i := if i=n then 0 else i) (j := if j=n then 0 else j)
    (by split <;> omega) (by split <;> omega) h
  split_ifs at this <;> omega

end RingOrder

variable [DecidableEq ι] {s w : ι → ℕ} {A S : Finset ι}

omit [DecidableEq ι] in
lemma CPacks.restrict (h : CPacks n s w S) (sa : A ⊆ S) : CPacks n s w A :=
  fun i hi j hj => h i (sa hi) j (sa hj)

omit [DecidableEq ι] in
lemma exists_cut (hn : 0 < n) (hs : ∀ i ∈ A, s i < n)
    (hw : ∀ i ∈ A, 2*w i+1 ≤ n) (pa : CPacks n s w A) :
    ∃ p < n, p ∉ A.biUnion (cInt n s w) := by
  by_cases h : A.Nonempty
  case neg =>
    exact ⟨0,hn,by simp [not_nonempty_iff_eq_empty.mp h]⟩
  obtain ⟨i,hi⟩ := h
  refine ⟨s i,hs i hi,?_⟩
  intro hm
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp hm
  obtain ⟨x,hx,hx'⟩ := mem_image.mp he
  obtain ⟨hx0,hxt⟩ := mem_Ioo.mp hx
  have h0 : rot n (s i) 0 = s i := by rw [rot,Nat.add_zero,Nat.mod_eq_of_lt (hs i hi)]
  by_cases ne : i = j
  · subst j
    have := rot_inj (hs i hi) (by omega : 0<n) (lt_of_lt_of_le hxt (hw i hi)) (h0.trans hx'.symm)
    omega
  exact disjoint_left.mp (pa i hi j hj ne) (mem_image.mpr ⟨0,mem_range.mpr (by omega),h0⟩)
    (mem_image.mpr ⟨x,mem_range.mpr hxt,hx'⟩)

omit [DecidableEq ι] in
lemma unroll_pack {p : ℕ} (hp : p<n)
    (pa : CPacks n s w A) : Pack (fun i => shift n p (s i))
      (fun i => shift n p (s i)+2*w i+1) A := by
  intro i hi j hj ne
  dsimp
  by_contra! bad
  let t := max (shift n p (s i)) (shift n p (s j))
  have mem (a : ι) (l : shift n p (s a) ≤ t) (u : t < shift n p (s a)+2*w a+1) :
      rot n p t ∈ cEdge n s w a := by
    refine mem_image.mpr ⟨t-shift n p (s a),mem_range.mpr (by omega),?_⟩
    rw [← rot_shift hp,Nat.add_sub_of_le l]
  exact disjoint_left.mp (pa i hi j hj ne) (mem i (le_max_left _ _) (by unfold t;omega))
    (mem j (le_max_right _ _) (by unfold t;omega))

theorem RingOrder.shortcuts (C : RingOrder G n) (hs : ∀ i ∈ A, s i < n)
    (hw : ∀ i ∈ A, 2*w i+1 ≤ n) (ch : ∀ i ∈ A, C.Chord (s i) (2*w i+1))
    (pa : CPacks n s w A) (len : 2 * (∑ i ∈ A, w i) + 3 ≤ n) :
    HasLength G (n - 2 * ∑ i ∈ A, w i) := by
  have pos := C.pos
  obtain ⟨p,hp,hno⟩ := exists_cut (by omega : 0<n) hs hw pa
  let l := fun i => shift n p (s i)
  let r := fun i => l i+2*w i+1
  have edge : ∀ i ∈ A, G.Adj (C.atP p (l i)) (C.atP p (r i)) := by
    intro i hi
    have left : C.atP p (l i) = C.v (s i) := by
      change C.v (rot n p (shift n p (s i) + 0)) = _
      rw [rot_shift hp,rot,Nat.add_zero,Nat.mod_eq_of_lt (hs i hi)]
    rw [left]
    unfold r l
    rw [Nat.add_assoc,RingOrder.atP,rot_shift hp]
    exact ch i hi
  have bd : ∀ i ∈ A, 0 ≤ l i ∧ r i ≤ n := by
    intro i hi
    refine ⟨Nat.zero_le _,?_⟩
    unfold r
    rw [Nat.add_assoc]
    exact cut_bound (s := s) (w := w) hp (i := i) (fun e => hno (mem_biUnion.mpr ⟨i,hi,e⟩))
  obtain ⟨k,hk,q⟩ := Route.replace A l r w (Nat.zero_le n) (fun i _ _ => C.along p i)
    bd (by intros; rfl) edge (unroll_pack hp pa)
  rw [show n-2*(∑ i ∈ A, w i) = k by omega]
  exact q.full (by omega) (C.periodic p) (fun _ _ => C.inject_tail hp)
end CycleLengths
