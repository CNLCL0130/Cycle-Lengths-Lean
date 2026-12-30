import CycleLengths.Residues

namespace CycleLengths.Dense
open Finset
open scoped Pointwise
variable {ι : Type*} {I : Finset ι} {U : ι → Finset ℕ}
  {h g d t : ℕ} {A B : Finset ℕ}

def top (A : Finset ℕ) := A.sup id
def total (I : Finset ι) (U : ι → Finset ℕ) := ∑ i ∈ I, top (U i)
def Rich (g h d : ℕ) (A : Finset ℕ) : Prop :=
  0 ∈ A ∧ A.gcd id = d ∧ h ≤ g*#A ∧ top A ≤ h

lemma le_top {x : ℕ} (hx : x ∈ A) : x ≤ top A := le_sup (f:=id) hx
lemma top_mem (ha : 0 ∈ A) : top A ∈ A := by
  obtain ⟨x,hx,e⟩ := sup_mem_of_nonempty (f:=id) (show A.Nonempty from ⟨0,ha⟩)
  exact (show x = top A from e) ▸ hx

lemma top_pos (h : Rich g t 1 A) : 0 < top A := by
  by_contra! bad
  have z : A.gcd id = 0 := gcd_eq_zero_iff.mpr (fun x hx => Nat.eq_zero_of_le_zero
    ((le_top hx).trans bad))
  have := h.2.1
  omega

lemma sum_zero (z : ∀ i ∈ I, 0 ∈ U i) : (0:ℕ) ∈ ∑ i ∈ I, U i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I out ih =>
    rw [sum_insert out]
    simpa using add_mem_add (z a (mem_insert_self _ _))
      (ih (fun i hi => z _ (mem_insert_of_mem hi)))

lemma generate (ht : 0<t) (ha : A.gcd id = 1) :
    AddSubgroup.closure (residues t A : Set (ZMod t)) = ⊤ := by
  classical
  letI : NeZero t := ⟨ht.ne'⟩
  let H := AddSubgroup.closure (residues t A : Set (ZMod t))
  have d := subgroup_gcd ht (B:=A) H AddSubgroup.subset_closure
  rw [ha,mul_one] at d
  have u : Nat.card (ZMod t) = t := by rw [Nat.card_eq_fintype_card,ZMod.card]
  have l : 0 < Nat.card H := Nat.card_pos
  have v := Nat.le_of_dvd l d
  have r := Nat.card_le_card_of_injective (Subtype.val : H → ZMod t) Subtype.val_injective
  apply H.eq_top_of_card_eq
  omega

lemma res_plus (t : ℕ) (A B : Finset ℕ) :
    residues t (A+B) = residues t A + residues t B := by
  ext z
  constructor
  · intro v
    obtain ⟨u,hu,rfl⟩ := mem_image.mp v
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hu
    rw [Nat.cast_add]
    exact add_mem_add (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  intro v
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp v
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨u+w,add_mem_add hu hw,Nat.cast_add _ _⟩

lemma univ_size [NeZero t] {X : Finset (ZMod t)} :
    X = univ ↔ t ≤ #X := by
  have h : #(univ : Finset (ZMod t)) = t := by rw [card_univ,ZMod.card]
  exact ⟨fun e => by rw [e,h],fun e => eq_of_subset_of_card_le (subset_univ _) (by omega)⟩

lemma expansion (ht : 0 < t) [NeZero t] (r : Rich g h 1 A) (u : top A ≤ t)
    (hb : 0 ∈ B) (bad : residues t (A+B) ≠ univ) :
    4*g*#(residues t B)+h ≤ 4*g*#(residues t (A+B)) := by
  have h0 : 0 ∈ residues t A := mem_image.mpr ⟨0,r.1,Nat.cast_zero⟩
  have b0 : 0 ∈ residues t B := mem_image.mpr ⟨0,hb,Nat.cast_zero⟩
  rw [res_plus,add_comm (residues t A)] at bad ⊢
  obtain ⟨k,_,kp,w,z⟩ := lemma3_6 h0 (generate ht r.2.1) ⟨0,b0⟩ bad
  have low := residue_card (A:=A) (fun _ h => (le_top h).trans u)
  have pos := card_pos.mpr (show (residues t A).Nonempty from ⟨0,h0⟩)
  have e : #(residues t B)*4 + #A ≤ #(residues t B + residues t A)*4 := by omega
  have x := Nat.mul_le_mul_left g e
  rw [Nat.mul_add,Nat.mul_comm _ 4,← Nat.mul_assoc,Nat.mul_comm g 4] at x
  rw [Nat.mul_comm _ 4,← Nat.mul_assoc,Nat.mul_comm g 4] at x
  have := r.2.2.1
  omega

lemma count (ht : 0 < t) [NeZero t] (r : ∀ i ∈ I, Rich g h 1 (U i))
    (small : ∀ i ∈ I, top (U i) ≤ t) (bad : residues t (∑ i ∈ I, U i) ≠ univ) :
    #I*h ≤ 4*g*#(residues t (∑ i ∈ I, U i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I out ih =>
    rw [sum_insert out] at bad ⊢
    have ra := r a (mem_insert_self _ _)
    have rr : ∀ i ∈ I, Rich g h 1 (U i) := fun _ hi => r _ (mem_insert_of_mem hi)
    have nz := sum_zero (fun _ hi => (rr _ hi).1)
    have e := expansion ht ra (small a (mem_insert_self _ _)) nz bad
    have sub : residues t (∑ i ∈ I, U i) ⊆ residues t (U a + ∑ i ∈ I, U i) :=
      image_subset_image (fun _ hx => by simpa using add_mem_add ra.1 hx)
    have ne : residues t (∑ i ∈ I, U i) ≠ univ := by
      intro eq
      rw [eq] at sub
      exact bad (Subset.antisymm (subset_univ _) sub)
    have le := ih rr (fun _ hi => small _ (mem_insert_of_mem hi)) ne
    rw [card_insert_of_not_mem out,Nat.add_mul,one_mul]
    omega

lemma full (gp : 0 < g) (ht : 0<t) [NeZero t] (th : t ≤ h) (r : ∀ i ∈ I, Rich g h 1 (U i))
    (small : ∀ i ∈ I, top (U i) ≤ t) (big : 4*g ≤ #I) :
    residues t (∑ i ∈ I, U i) = univ := by
  by_contra neg
  have le := count ht r small neg
  have bound := (Nat.mul_le_mul big th).trans le
  exact neg (univ_size.mpr (Nat.le_of_mul_le_mul_left bound (by omega)))
end CycleLengths.Dense
