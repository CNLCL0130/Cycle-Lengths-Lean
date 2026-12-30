import CycleLengths.Sheet
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh Paired
open scoped Pointwise
variable {V : Type*} {G : SimpleGraph V} {n h s t z b r m l e g : ℕ} {P : Segment G n}
  {X : Duo n} {Y : Slice n} {K : Row} {D : Sheet}

lemma Sheet.Valid.enclose (u : D.Valid P Y h s m l) (v : P.Live X K h)
    (left : P.Saving X.L.hi Y.lo e) (right : P.Saving Y.hi X.R.lo g)
    (strict : 0<l → X.L.hi < Y.lo) :
    (D.push P X K (e+g)).Valid P X.outer h (e+g+s) (X.count K+m) (l+1) := by
  have middle (j) (hj : j ∈ P.dual X) (z) (hz : P.Saving Y.lo Y.hi z) :
      P.Saving X.L.lo X.R.hi (e+z+g+j) := wrap hj ((left.join hz).join right)
  have pos (i) (hi : i ∈ D.I) : X.L.hi < Y.lo := strict
    (u.size ▸ card_pos.mpr ⟨i,hi⟩)
  have lt (i) (hi : i ∈ D.I) : X.L.lo < i :=
    X.L.order.trans_lt ((pos i hi).trans_le (u.key i hi))
  have ne (i) (hi : i ∈ D.I) : i ≠ X.L.lo := (lt i hi).ne'
  have out : X.L.lo ∉ D.I := fun x => ne _ x rfl
  have fit : e+g+s+X.width ≤ X.R.hi-X.L.lo := by
    have a := ((left.join u.start).join right).strict X.gap (X.R.order.trans X.R.bound)
    have := X.L.order
    have := X.R.order
    unfold Duo.width;omega
  have bounds (i) (hi : i ∈ D.I) : e+g+D.w i+X.width ≤ X.R.hi-X.L.lo := by
    have := left.strict (pos i hi) (Y.order.trans Y.bound)
    have := right.bound
    have := u.fit i hi
    have := X.L.order
    have := X.R.order
    unfold Duo.width;omega
  constructor
  · change P.Saving X.L.lo X.R.hi _
    rw [show e+g+s=e+s+g+0 by omega]
    exact middle 0 v.spec.zero s u.start
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact le_rfl
    exact (lt i hi).le
  · simp [push,out,u.size]
  · simp only [push,sum_insert out,Function.update_self]
    rw [sum_congr rfl (show ∀ i ∈ D.I, Function.update D.k X.L.lo (X.count K) i = D.k i from
      fun i hi => Function.update_of_ne (ne i hi) _ _),u.mass]
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa only [push,Function.update_self] using v.spec
    simpa only [push,Function.update_of_ne (ne i hi)] using u.spec i hi
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa only [push,Function.update_self] using v.size
    simpa only [push,Function.update_of_ne (ne i hi)] using u.cap i hi
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simp only [push,Function.update_self,Duo.outer]
      exact ⟨fit,le_of_eq (Nat.add_sub_of_le X.outer.order)⟩
    simp only [push,Function.update_of_ne (ne i hi),Duo.outer]
    have := u.fit i hi
    have := bounds i hi
    have a : X.L.lo ≤ X.R.hi := X.outer.order
    omega
  · intro i hi j hj ij
    rcases mem_insert.mp hj with rfl|hj
    · rcases mem_insert.mp hi with rfl|hi
      · exact False.elim (lt_irrefl _ ij)
      exact False.elim (not_lt.mpr (lt i hi).le ij)
    rcases mem_insert.mp hi with rfl|hi
    · simpa only [push,Function.update_self,Function.update_of_ne (ne j hj)] using bounds j hj
    simp only [push,Function.update_of_ne (ne j hj),Function.update_of_ne (ne i hi)]
    exact (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (u.order i hi j hj ij) _)
  intro i hi t ht y hy
  rcases mem_insert.mp hi with rfl|hi
  · simp only [push,Function.update_self,prev_zero lt,mem_singleton] at ht hy ⊢
    subst y
    have := (v.spec.link t ht).2
    exact ⟨_,by omega,through_save v ht⟩
  simp only [push,Function.update_of_ne (ne i hi),prev_more lt hi] at ht hy ⊢
  obtain ⟨j,hj,z,hz,rfl⟩ := mem_add.mp hy
  obtain ⟨w,hw,p⟩ := u.reach i hi t ht z hz
  exact ⟨_,by omega,middle j hj w p⟩
end CycleLengths.Segment
