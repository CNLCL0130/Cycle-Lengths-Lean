import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.GroupTheory.Coset.Card

/-! Lemma 3.6. The argument only needs a finite abelian group. -/
open Finset
open scoped Pointwise
namespace CycleLengths
namespace Atom
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def good (B A : Finset G) : Prop := A.Nonempty ∧ A + B ≠ univ
def diff (B A : Finset G) : ℕ := #(A+B) - #A

structure Smallest (B H : Finset G) : Prop where
  ok : good B H
  least : ∀ A, good B A → diff B H ≤ diff B A
  small : ∀ A, good B A → diff B A ≤ diff B H → #H ≤ #A

variable {B H X : Finset G}

omit [Fintype G] in
lemma monotoneCard (hB : 0 ∈ B) (A : Finset G) : #A ≤ #(A+B) :=
  card_le_card fun x h => by simpa using add_mem_add h hB

omit [Fintype G] in
lemma shift (A B : Finset G) (g : G) : #(A + {g} + B) = #(A+B) := by
  rw [add_right_comm, card_add_singleton]

lemma exists_atom (h : good B X) : ∃ H, Smallest B H ∧ 0 ∈ H := by
  classical
  let D := (univ : Finset (Finset G)).filter (good B)
  have hD (A : Finset G) : A ∈ D ↔ good B A := by simp [D]
  obtain ⟨P, hp, hp'⟩ := exists_min_image D (diff B) ⟨X,(hD _).2 h⟩
  let E := D.filter (fun A => diff B A ≤ diff B P)
  obtain ⟨A, ha, ha'⟩ := exists_min_image E card ⟨P,mem_filter.mpr ⟨hp,le_rfl⟩⟩
  obtain ⟨ha₁,ha₂⟩ := mem_filter.mp ha
  obtain ⟨⟨x,hx⟩,hne⟩ := (hD _).mp ha₁
  have hz : 0 ∈ A + {-x} := by simpa using add_mem_add hx (mem_singleton_self (-x))
  have he : diff B (A + {-x}) = diff B A := by rw [diff,shift,card_add_singleton]; rfl
  refine ⟨A+{-x},⟨⟨⟨0,hz⟩,?_⟩,?_,?_⟩,hz⟩
  · rw [← card_lt_iff_ne_univ, shift]
    exact (card_lt_iff_ne_univ _).mpr hne
  · intro Y hY
    rw [he]
    exact ha₂.trans (hp' Y ((hD _).2 hY))
  · intro Y hY hy
    rw [card_add_singleton]
    rw [he] at hy
    exact ha' Y (mem_filter.mpr ⟨(hD _).2 hY,hy.trans ha₂⟩)

lemma exterior (hs : Smallest B H) : #(H+B) + #H ≤ Fintype.card G := by
  let C := (H+B)ᶜ
  have hc : #(-C) = Fintype.card G - #(H+B) := by rw [card_neg]; exact card_compl _
  have sub : -C+B ⊆ (-H)ᶜ := by
    intro z hz
    obtain ⟨y,hy,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_neg.mp hy
    apply mem_compl.mpr
    intro h
    obtain ⟨v,hv,hv'⟩ := mem_neg.mp h
    have hvu : v+b=u := by
      rw [← sub_eq_iff_eq_add] at hv'
      apply neg_injective
      rw [neg_add, ← sub_eq_add_neg]
      exact hv'
    exact (mem_compl.mp hu) (hvu ▸ add_mem_add hv hb)
  have bound := card_le_card sub
  rw [card_compl, card_neg] at bound
  have gt := (card_lt_iff_ne_univ _).mpr hs.ok.2
  have pos := card_pos.mpr hs.ok.1
  have gd : good B (-C) := ⟨card_pos.mp (by omega),(card_lt_iff_ne_univ _).mp (by omega)⟩
  have hh := hs.small (-C) gd (by unfold diff; omega)
  omega

lemma invariant (hB : 0 ∈ B) (hs : Smallest B H) (hz : 0 ∈ H)
    (g : G) (hg : g ∈ H) : H + {g} = H := by
  let T := H + {g}
  have ht : #T = #H := card_add_singleton _ _
  have ht' : #(T+B) = #(H+B) := shift H B g
  have gi : good B (H ∩ T) := by
    refine ⟨⟨g,mem_inter.mpr ⟨hg,?_⟩⟩,?_⟩
    · simpa [T] using add_mem_add hz (mem_singleton_self g)
    · exact (card_lt_iff_ne_univ _).mp ((card_le_card (add_subset_add inter_subset_left
        (Subset.refl B))).trans_lt ((card_lt_iff_ne_univ _).mpr hs.ok.2))
  have submod : #((H ∪ T)+B) + #((H ∩ T)+B) ≤ #(H+B) + #(T+B) := by
    rw [union_add, ← card_union_add_card_inter (H+B) (T+B)]
    exact Nat.add_le_add_left (card_le_card inter_add_subset) _
  have lo := hs.least _ gi
  have pos := card_pos.mpr gi.1
  have room := exterior hs
  have il := monotoneCard hB (H ∩ T)
  have gu : good B (H ∪ T) := by
    refine ⟨hs.ok.1.mono subset_union_left,(card_lt_iff_ne_univ _).mp ?_⟩
    unfold diff at lo
    omega
  have up := hs.least _ gu
  have ul := monotoneCard hB (H ∪ T)
  have orig := monotoneCard hB H
  have inc := card_union_add_card_inter H T
  have ge := hs.small _ gi (by unfold diff at *; omega)
  have eq : H ∩ T = H := eq_of_subset_of_card_le inter_subset_left ge
  exact (eq_of_subset_of_card_le (s := H) (t := T)
    (by exact inter_eq_left.mp eq) ht.le).symm
end Atom

open Atom in
theorem lemma3_6 {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {X B : Finset G} (hz : 0 ∈ B) (gen : AddSubgroup.closure (B : Set G) = ⊤)
    (hx : X.Nonempty) (hne : X+B ≠ univ) :
    ∃ h : ℕ, h ∣ Fintype.card G ∧ 0 < h ∧
      max h (#B-h) ≤ #(X+B)-#X ∧ #B ≤ 2 * max h (#B-h) := by
  obtain ⟨H, hs, h0⟩ := exists_atom (B := B) (X := X) ⟨hx,hne⟩
  have inv := invariant hz hs h0
  let K : AddSubgroup G := {
    carrier := ↑H
    zero_mem' := h0
    add_mem' := by
      intro a b ha hb
      change a+b ∈ H
      exact inv b hb ▸ add_mem_add (show a ∈ H from ha) (mem_singleton_self b)
    neg_mem' := by
      intro a ha
      have hm : 0 ∈ H+{a} := (inv a ha).symm ▸ h0
      obtain ⟨x,hx',y,hy,hxy⟩ := mem_add.mp hm
      rw [mem_singleton.mp hy] at hxy
      exact (eq_neg_of_add_eq_zero_left hxy) ▸ hx'
  }
  have dvd : #H ∣ Fintype.card G := by
    have d := AddSubgroup.card_addSubgroup_dvd_card K
    rw [Nat.card_eq_fintype_card (α := G)] at d
    have hh : Nat.card K = #H := by
      change Nat.card {x // x ∈ H} = _
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rwa [hh] at d
  obtain ⟨b,hb,hout⟩ : ∃ b ∈ B, b ∉ H := by
    by_contra! hall
    have le : AddSubgroup.closure (B : Set G) ≤ K := (AddSubgroup.closure_le _).2 hall
    rw [gen] at le
    apply hs.ok.2
    exact eq_univ_of_forall fun x => by
      have xx : x ∈ H := le (show x ∈ (⊤ : AddSubgroup G) from trivial)
      simpa using add_mem_add xx hz
  have dis : Disjoint H (H + {b}) := by
    refine disjoint_left.mpr ?_
    intro z hzh ht
    obtain ⟨x,hx',y,hy,hxy⟩ := mem_add.mp ht
    rw [mem_singleton.mp hy] at hxy
    have hm := K.sub_mem (show z ∈ K from hzh) (show x ∈ K from hx')
    rw [← hxy,add_sub_cancel_left] at hm
    exact hout hm
  have c := card_le_card (show H ∪ (H+{b}) ⊆ H+B from union_subset
    (fun x hx' => by simpa using add_mem_add hx' hz)
    (add_subset_add (Subset.refl H) (singleton_subset_iff.mpr hb)))
  rw [card_union_of_disjoint dis,card_add_singleton] at c
  have d := card_le_card (show B ⊆ H+B from fun x hx' => by simpa using add_mem_add h0 hx')
  have low := hs.least X ⟨hx,hne⟩
  unfold diff at low
  exact ⟨#H,dvd,card_pos.mpr hs.ok.1,by omega,by omega⟩
end CycleLengths
