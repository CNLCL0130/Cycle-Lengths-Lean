import CycleLengths.Tuning
namespace CycleLengths.Raise
open Finset Mesh
variable {ι : Type*} {I : Finset ι} {z : ι → ℕ} {E : ι → Row}
  {M D L e K m k t Q N l : ℕ} {J X : Row} {β : ℚ}

structure Slots (I : Finset ι) (z : ι → ℕ) (l t Q : ℕ) : Prop where
  left : ∀ i ∈ I, l+Q+1 ≤ z i
  right : ∀ i ∈ I, z i+Q ≤ l+t
  dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → z i+2*Q+1 ≤ z j ∨ z j+2*Q+1 ≤ z i

lemma allocate (l : ℕ) (sz : #I ≤ m) (room : m*(2*Q+1) ≤ t) :
    ∃ z, Slots I z l t Q := by
  classical
  let f := fun i => if h : i ∈ I then (I.equivFin ⟨i,h⟩).val else 0
  let w := 2*Q+1
  have u (i) (h : i ∈ I) : f i<m := by
    rw [show f i=(I.equivFin ⟨i,h⟩).val by simp [f,h]]
    exact lt_of_lt_of_le (Fin.isLt _) sz
  refine ⟨fun i => l+Q+1+f i*w,⟨fun _ _ => Nat.le_add_right _ _,?_,?_⟩⟩
  · intro i hi
    have le := (Nat.mul_le_mul_right w (u i hi)).trans room
    rw [Nat.succ_mul] at le
    unfold w at *
    omega
  intro i hi j hj ne
  have a : f i ≠ f j := by
    intro he
    simp only [f,dif_pos hi,dif_pos hj] at he
    exact ne (congrArg Subtype.val (I.equivFin.injective (Fin.ext he)))
  rcases lt_or_gt_of_ne a with v|v
  · have := Nat.mul_le_mul_right w v
    rw [Nat.succ_mul] at this
    left
    unfold w at *
    omega
  have := Nat.mul_le_mul_right w v
  rw [Nat.succ_mul] at this
  right
  unfold w at *
  omega

lemma Slots.halves (r : Slots I z l t Q) (qp : 0<Q) (le : t ≤ N) {i} (h : i ∈ I) :
    Halves (Ico l (l+N)) Q (z i) := by
  have := r.left i h
  have := r.right i h
  exact ⟨by omega,by omega,Ico_subset_Ico (by omega) (by omega),Ico_subset_Ico (by omega) (by omega)⟩

lemma Tuning.width (u : Tuning k m M D L e K β) (big : cutoff k m M L e K ≤ N) :
    0<halfWidth N k m ∧ m*(2*halfWidth N k m+1) ≤ inset N k ∧
    3*N ≤ halfWidth N k m*L ∧ 4*inset N k ≤ N := by
  have p := u.kp
  unfold cutoff at big
  have l : 4*m*k ≤ N := by omega
  obtain ⟨a,b,c⟩ := half_width (by omega : 0<k) u.mp l
  have v : k ≤ N := (Nat.le_mul_of_pos_left k (by have := u.mp;omega : 0<4*m)).trans l
  exact ⟨a,b,by rwa [u.lambda],inset_small p v⟩

lemma mass_bound (hp : 0<#J) (num : mass J X I E ≤ #J) :
    mean X J + ∑ i ∈ I, mean (E i) J ≤ 1 := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hp)
  rw [← mass_eq,one_mul]
  exact Nat.cast_le.mpr num

lemma common (hp : 0<#J) (kp : 0<k) (many : #J ≤ k*#(J ∩ X)) :
    1/(k:ℚ) ≤ mean X J := by
  rw [mean_eq,div_le_div_iff₀ (Nat.cast_pos.mpr kp) (Nat.cast_pos.mpr hp),one_mul,mul_comm]
  exact Nat.cast_le.mpr many |>.trans (by rw [Nat.cast_mul])

lemma prepare (u : Tuning k m M D L e K β) (big : cutoff k m M L e K ≤ N)
    (cell : J=Ico l (l+N)) (r : Slots I z l (inset N k) (halfWidth N k m))
    (sz : #I ≤ m) (total : mass J X I E ≤ N)
    (clean : Clean M (refinement K L) β X J) (rich : N ≤ k*#(J ∩ X))
    (cl : ∀ i ∈ I, Clean M (refinement K L) β (E i) J)
    (ri : ∀ i ∈ I, N ≤ k*#(J ∩ E i)) :
    Prepared M D L e K m β J X (N-2*inset N k) (halfWidth N k m) (l+N-inset N k) I z E := by
  have a : #J=N := by rw [cell,Nat.card_Ico];omega
  obtain ⟨qp,_,fit,little⟩ := u.width big
  unfold cutoff at big
  have kp := u.kp
  have kp' : 0<k := by omega
  have p := u.plan.kp
  have np : 0<#J := by omega
  have v : M*e ≤ #J := by omega
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr v) u.plan.cfg.be.le
  rw [Nat.cast_mul,mul_left_comm,u.plan.pe,mul_one] at h
  refine ⟨u.plan,⟨_,_,cell⟩,by omega,h,by omega,by omega,by omega,by omega,by omega,
    by rw [cell];exact Ico_subset_Ico (by omega) (by omega),clean,
    by linarith [u.seed,common (X:=X) np kp' (by rwa [a])],sz,?_,cl,?_,
    mass_bound np (by rwa [a])⟩
  · intro i hi
    rw [cell]
    exact r.halves qp (by omega) hi
  intro i hi
  have q := common (X:=E i) np kp' (by rw [a];exact ri i hi)
  exact ⟨u.high.trans q,u.cap.trans q⟩
end CycleLengths.Raise
