import CycleLengths.Initial
import CycleLengths.IntervalSum
namespace CycleLengths.Paired
open Finset Mesh Dense
open scoped Pointwise
variable {ι : Type*} {I : Finset ι} {J : ι → Row}
  {h g d q : ℕ} {A : Row}

lemma first [LinearOrder ι] (I : Finset ι) (q : ℕ) :
    ∃ C ⊆ I, #C ≤ q ∧ ∀ i ∈ I, i ∉ C → #C=q ∧ ∀ j ∈ C, j < i := by
  induction q with
  | zero => exact ⟨∅,empty_subset _,le_rfl,by simp⟩
  | succ q ih =>
    obtain ⟨C,s,u,r⟩ := ih
    by_cases e : (I \ C).Nonempty
    · obtain ⟨x,hx,f⟩ := exists_min_image _ id e
      obtain ⟨xI,xC⟩ := mem_sdiff.mp hx
      refine ⟨insert x C,insert_subset xI s,by rw [card_insert_of_not_mem xC];omega,?_⟩
      intro i hi out
      simp only [mem_insert,not_or] at out
      obtain ⟨ne,ex⟩ := out
      obtain ⟨eq,lt⟩ := r _ hi ex
      refine ⟨by rw [card_insert_of_not_mem xC,eq],?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact lt_of_le_of_ne (f i (mem_sdiff.mpr ⟨hi,ex⟩)) (Ne.symm ne)
      exact lt j hj
    exact ⟨C,s,by omega,fun i hi out => False.elim (e ⟨i,mem_sdiff.mpr ⟨hi,out⟩⟩)⟩

structure Wide (g h d : ℕ) (A : Row) : Prop where
  rich : Rich g h d A
  pos : 0 < d
  bound : d ≤ g
  span : h ≤ g*top A
  small : d ≤ h

lemma wide (z : 0 ∈ A) (upper : ∀ x ∈ A, x ≤ h) (hp : 0<h)
    (big : h ≤ g*(#A-1)) : Wide g h (A.gcd id) A := by
  let d := A.gcd id
  have large : 1 < #A := by
    by_contra! s
    rw [Nat.sub_eq_zero_of_le s,Nat.mul_zero] at big
    omega
  have dp : 0<d := by
    by_contra! no
    have sub : A ⊆ {0} := fun x hx => mem_singleton.mpr
      (gcd_eq_zero_iff.mp (show A.gcd id = 0 from Nat.eq_zero_of_le_zero no) x hx)
    have l := card_le_card sub
    rw [card_singleton] at l;omega
  have t : top A ≤ h := upper _ (top_mem z)
  have div (x) (hx : x ∈ A) : d ∣ x := gcd_dvd (f:=id) hx
  have bound : #A ≤ top A/d+1 := by
    rw [← card_range (top A/d+1)]
    apply card_le_card_of_injOn (fun x => x/d)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_top hx)))
    intro x hx y hy eq
    have s := congrArg (d*·) eq
    dsimp at s
    rwa [Nat.mul_div_cancel' (div _ hx),Nat.mul_div_cancel' (div _ hy)] at s
  have le := (Nat.mul_le_mul_left d (show #A-1 ≤ top A/d by omega)).trans
    (Nat.mul_div_le _ _)
  have m : d ≤ top A := (Nat.le_mul_of_pos_right d (show 0 < #A-1 by omega)).trans le
  exact ⟨⟨z,rfl,big.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)),t⟩,dp,
    Nat.le_of_mul_le_mul_right (le.trans (t.trans big)) (by omega),
    big.trans (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ dp).trans le)),m.trans t⟩

def quota (g : ℕ) := g*(2*margin g+6)

lemma wide_total (gp : 0<g) (r : ∀ i ∈ I, Wide g h d (J i)) (size : #I=quota g) :
    2*(margin g*h)+6*h ≤ total I J := by
  have w := sum_le_sum (s:=I) (f:=fun _ => h) (g:=fun i => g*top (J i))
    fun i hi => (r i hi).span
  rw [sum_const,smul_eq_mul,size,quota,Nat.mul_assoc,← Finset.mul_sum] at w
  rw [Nat.add_mul,Nat.mul_assoc] at w
  exact Nat.le_of_mul_le_mul_left w gp

def Flexible (I : Finset ι) (J : ι → Row) (f : ι → ℕ) (h d : ℕ) :=
  ∀ x ≤ h, ∀ t ≤ h, (x:ZMod d)=(t:ZMod d) →
    ∃ y ∈ ∑ i ∈ I, J i, y+x=(∑ i ∈ I, f i)+t

lemma middle (gp : 0<g) (dp : 0<d) (dh : d ≤ h) (r : ∀ i ∈ I, Wide g h d (J i))
    (size : #I=quota g) :
    ∃ f, (∀ i ∈ I, f i ∈ J i) ∧ Flexible I J f h d := by
  let u := margin g*h+h
  let v := d*(u/d+1)
  have lo : u<v := Nat.lt_mul_div_succ _ dp
  have hi : v ≤ u+h := by
    unfold v
    rw [Nat.mul_succ]
    have := Nat.mul_div_le u d;omega
  have tot := wide_total gp r size
  have dvd : d ∣ v := dvd_mul_right _ _
  have inter := fun {z} (dv : d ∣ z) (l : margin g*h ≤ z)
    (a : z+margin g*h ≤ total I J) =>
      interval_sum gp dp (fun i hi => (r i hi).rich) dv l a
  obtain ⟨f,hf,eq⟩ := Segment.sum_iff.mp (inter dvd (by unfold u at *;omega)
    (by unfold u at *;omega))
  refine ⟨f,hf,?_⟩
  intro x hx t ht e
  have next : d ∣ v+t-x := by
    have eqv : (v:ZMod d)=0 := by
      simp [v]
    have z : ((v+t-x:ℕ):ZMod d)=(↑(0:ℕ):ZMod d) := by
      rw [Nat.cast_sub (by unfold u at *; omega : x ≤ v+t),Nat.cast_add,eqv,e]
      simp
    exact Nat.dvd_of_mod_eq_zero (by
      simpa only [Nat.zero_mod] using
        (show (v+t-x)%d=0%d from (ZMod.natCast_eq_natCast_iff _ _ _).mp z))
  refine ⟨_,inter next ?_ ?_,?_⟩ <;> unfold u at * <;> omega
end CycleLengths.Paired
