import CycleLengths.Additive
import CycleLengths.Olson
import CycleLengths.OneInterval
namespace CycleLengths
open Finset
open scoped Pointwise

def residues (d : ℕ) (A : Finset ℕ) := A.image (fun n : ℕ => (n : ZMod d))

lemma residue_card {d : ℕ} {A : Finset ℕ} (small : ∀ x ∈ A, x ≤ d) :
    #A ≤ #(residues d A)+1 := by
  have sub : (A.erase d).image (fun x : ℕ => (x : ZMod d)) ⊆ residues d A :=
    image_mono _ (erase_subset _ _)
  have le := card_le_card sub
  have h (x) (hx : x ∈ A.erase d) : x<d :=
    lt_of_le_of_ne (small x (mem_erase.mp hx).2) (mem_erase.mp hx).1
  rw [card_image_of_injOn] at le
  · by_cases hd : d ∈ A
    · have := card_erase_add_one hd
      omega
    rw [erase_eq_of_not_mem hd] at le;omega
  intro x hx y hy e
  have g := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt (h x hx),ZMod.val_natCast_of_lt (h y hy)] at g

lemma residue_sum {A B S : Finset ℕ} {d : ℕ} (pos : 0<d) (ha : 0 ∈ A) (hd : d ∈ A)
    (h : A+B ⊆ S) : #(residues d A + residues d B) + #B ≤ #S := by
  let U := B.image (d+·)
  have sub : U ⊆ S := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact h (add_mem_add hd hb)
  have cu : #U = #B := card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)
  have surj : ∀ x ∈ A+B, ∃ y ∈ S \ U, (y : ZMod d) = x := by
    intro x hx
    have nz : (d : ZMod d) = 0 := by
      simp
    have aux : ∀ t : ℕ, t ∈ S → ∃ y ∈ S \ U, (y : ZMod d) = t := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht
        by_cases hu : t ∈ U
        · obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
          obtain ⟨y,hy,e⟩ := ih b (by omega) (h (by simpa using add_mem_add ha hb))
          exact ⟨y,hy,by simpa [nz] using e⟩
        exact ⟨t,mem_sdiff.mpr ⟨ht,hu⟩,rfl⟩
    exact aux x (h hx)
  have ss : residues d A + residues d B ⊆ residues d (S \ U) := by
    intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz,eq⟩ := surj _ (add_mem_add ha hb)
    exact mem_image.mpr ⟨z,hz,by rwa [Nat.cast_add] at eq⟩
  have le := (card_le_card ss).trans (card_image_le (f := fun x : ℕ => (x : ZMod d)) (s := S \ U))
  have := card_sdiff_add_card_eq_card sub
  omega

lemma subgroup_gcd {d : ℕ} (hd : 0 < d) {B : Finset ℕ}
    (H : AddSubgroup (ZMod d)) (s : (residues d B : Set (ZMod d)) ⊆ H) :
    d ∣ Nat.card H * B.gcd id := by
  classical
  letI : NeZero d := ⟨hd.ne'⟩
  have hh (x : ℕ) (hx : x ∈ B) : d ∣ Nat.card H * x := by
    let y : H := ⟨x,s (mem_image_of_mem _ hx)⟩
    have e : Nat.card H • (x : ZMod d) = 0 := by
      rw [Nat.card_eq_fintype_card]
      change Fintype.card H • (y : ZMod d) = 0
      rw [← H.coe_nsmul,card_nsmul_eq_zero]
      rfl
    have em : ((Nat.card H * x : ℕ) : ZMod d) = ↑(0 : ℕ) := by
      rw [Nat.cast_mul,← nsmul_eq_mul,Nat.cast_zero];exact e
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mp em
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using eq)
  have g := dvd_gcd (s := B) (f := fun i => Nat.card H * id i) hh
  rw [Finset.gcd_mul_left (f := id)] at g
  simpa using g

theorem force_modulus {A B S : Finset ℕ} {d : ℕ}
    (ha : 0 ∈ A) (hb : 0 ∈ B) (hd : d ∈ A) (h : A+B ⊆ S)
    (sa : ∀ x ∈ A, x ≤ d) (sb : ∀ x ∈ B, x ≤ d)
    (hsize : 4 * #S < d) (pa : 2*#S+3 < 3*#A+2*#B)
    (pb : 2*#S+3 < 5*#B) (pos : 0 < B.gcd id) :
    2 < B.gcd id := by
  classical
  have dp : 0<d := by omega
  letI : NeZero d := ⟨dp.ne'⟩
  let X := residues d A
  let Y := residues d B
  have a : #A ≤ #X+1 := residue_card sa
  have b : #B ≤ #Y+1 := residue_card sb
  have c : #(X+Y)+#B ≤ #S := residue_sum dp ha hd h
  have yz : 0 ∈ Y := mem_image.mpr ⟨0,hb,Nat.cast_zero⟩
  obtain ⟨H,he,hy,_,bound⟩ := small_sum_subgroup (X:=X) (Y:=Y) yz (by omega) (by omega)
  have eq : Nat.card H = #(Y-Y) := by
    calc
      Nat.card H = Nat.card {x // x ∈ Y-Y} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun x => Set.ext_iff.mp he x)
      _ = _ := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have div := subgroup_gcd dp (B := B) H hy
  have m : 0 < #(Y-Y) := card_pos.mpr ⟨_,sub_mem_sub yz yz⟩
  have lo := Nat.le_of_dvd (Nat.mul_pos (by omega) pos) div
  have cap : #X ≤ #S := by
    apply (card_image_le (f := fun x : ℕ => (x : ZMod d)) (s := A)).trans
    apply card_le_card
    exact fun x hx => h (by simpa using add_mem_add hx hb)
  by_contra! neg
  have := Nat.mul_le_mul_left (Nat.card H) neg
  omega
end CycleLengths
