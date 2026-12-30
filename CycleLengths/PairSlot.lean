import CycleLengths.PairChoice
import CycleLengths.Classes
namespace CycleLengths.Paired
open Finset Mesh
open scoped Pointwise
variable {ι : Type*} {I : Finset ι} {J : ι → Row} {f : ι → ℕ}
  {b h g d u a k c : ℕ} {S T A X : Row}

structure Specs (a k c : ℕ) (T A : Row) : Prop where
  pos : 0<a
  small : k ≤ a+1
  link : ∀ t ∈ T, 1 ≤ t ∧ t ≤ a
  zero : 0 ∈ A
  cost : ∀ j ∈ A, j < a
  first : k ≤ 4*#T+c*(#A-1)
  second : ∀ d, 0<d → (∀ j ∈ A, d ∣ j) → k ≤ 4*#(residues d T)*(a/d+1)

def slot (u a : ℕ) := Ico (u-a) u

lemma slot_size (le : a ≤ u) : #(slot u a)=a := by
  rw [slot,Nat.card_Ico];omega

lemma slot_count (le : a ≤ u) (small : ∀ t ∈ X, 1 ≤ t ∧ t ≤ a)
    (fill : ∀ x ∈ X, u-x ∈ S) : #X ≤ Budget.num S (slot u a) := by
  apply card_le_card_of_injOn (fun x => u-x)
  · intro x hx
    have := small _ hx
    exact mem_inter.mpr ⟨mem_Ico.mpr (by omega),fill _ hx⟩
  intro x hx y hy e
  have := small _ hx
  have := small _ hy
  dsimp at e;omega

lemma slot_classes (dp : 0<d) (le : a ≤ u)
    (fill : ∀ x, 1 ≤ x → x ≤ a → (x:ZMod d) ∈ residues d T → u-x ∈ S) :
    #(residues d T)*(a/d) ≤ Budget.num S (slot u a) := by
  let H := Ico 1 (1+d*(a/d))
  let X := H.filter (fun i : ℕ => (i:ZMod d) ∈ residues d T)
  have e : #(residues d T)*(a/d)=#X := by
    have v := sum_card_fiberwise_eq_card_filter H (residues d T) (fun i : ℕ => (i:ZMod d))
    change ∑ r ∈ residues d T, #(Raise.lane r H) = #X at v
    rw [sum_congr rfl (fun r _ => Raise.class_exact (i:=1) (m:=a/d) r dp rfl),
      sum_const,smul_eq_mul] at v
    exact v
  have w (t) (ht : t ∈ X) : 1 ≤ t ∧ t ≤ a := by
    have := mem_Ico.mp (mem_filter.mp ht).1
    have := Nat.mul_div_le a d
    omega
  rw [e]
  exact slot_count le w fun x hx => fill _ (w _ hx).1 (w _ hx).2 (mem_filter.mp hx).2

def pay (S H : Row) := min #H (4*Budget.num S H)

def tax (b c h : ℕ) := h/b+4*(b*c)+1

theorem Specs.payment (s : Specs a k c T A) (bp : 0<b) (hp : 0<h)
    (sz : a ≤ h) (le : a ≤ u) (hf : ∀ i ∈ I, f i ∈ J i)
    (flex : ∀ d, Wide (b*c) h d A → Flexible I J f h d)
    (reach : ∀ t ∈ T, ∀ y ∈ ∑ i ∈ I, J i, ∀ x : ℕ, y+x=(∑ i ∈ I, f i)+t → u-x ∈ S) :
    k ≤ pay S (slot u a) + tax b c h := by
  have l : k ≤ 4*Budget.num S (slot u a)+tax b c h := by
    by_cases big : h ≤ b*c*(#A-1)
    · let d := A.gcd id
      have r : Wide (b*c) h d A := wide s.zero
        (fun x hx => (s.cost _ hx).le.trans sz) hp big
      have w := s.second d r.pos fun _ hj => gcd_dvd (f:=id) hj
      have m : #(residues d T)*(a/d) ≤ Budget.num S (slot u a) := by
        apply slot_classes r.pos le
        intro x _ xa e
        obtain ⟨t,ht,eq⟩ := mem_image.mp e
        obtain ⟨y,hy,v⟩ := flex d r x (xa.trans sz) t ((s.link _ ht).2.trans sz) eq.symm
        exact reach t ht y hy x v
      letI : NeZero d := ⟨r.pos.ne'⟩
      have z := card_le_univ (residues d T)
      rw [ZMod.card] at z
      rw [Nat.mul_assoc,Nat.mul_succ] at w
      unfold tax
      rw [Nat.mul_add] at w
      exact w.trans (Nat.add_le_add (Nat.mul_le_mul_left _ m) ((Nat.mul_le_mul_left 4 (z.trans r.bound)).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))))
    have small : c*(#A-1) ≤ h/b := by
      apply (Nat.le_div_iff_mul_le bp).mpr
      rw [Nat.mul_comm,← Nat.mul_assoc];omega
    have v : #T ≤ Budget.num S (slot u a) := slot_count le s.link
      (fun t ht => reach t ht _ (Segment.sum_iff.mpr ⟨f,hf,rfl⟩) t rfl)
    have := s.first
    unfold tax;omega
  have := s.small
  rw [pay,slot_size le]
  rcases le_total a (4*Budget.num S (slot u a)) with h₁|h₂
  · rw [min_eq_left h₁];exact this.trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  rw [min_eq_right h₂];exact l
end CycleLengths.Paired
