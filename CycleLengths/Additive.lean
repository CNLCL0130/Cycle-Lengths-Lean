import Mathlib.GroupTheory.Coset.Card
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
open scoped Pointwise
namespace CycleLengths

theorem sum_lower {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B - 1 ≤ #(A+B) := by
  let a := A.max' hA
  let b := B.min' hB
  have ha : a ∈ A := max'_mem _ _
  have hb : b ∈ B := min'_mem _ _
  have inter : (A+{b}) ∩ ({a}+B) = {a+b} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_inter.mpr ⟨add_mem_add ha (mem_singleton_self _),
      add_mem_add (mem_singleton_self _) hb⟩, ?_⟩
    intro z hz
    obtain ⟨x,hx,t,ht,he⟩ := mem_add.mp (mem_inter.mp hz).1
    obtain ⟨s,hs,y,hy,hf⟩ := mem_add.mp (mem_inter.mp hz).2
    have xa : x ≤ a := le_max' _ _ hx
    have by' : b ≤ y := min'_le _ _ hy
    rw [mem_singleton.mp ht] at he
    rw [mem_singleton.mp hs] at hf
    omega
  have h := card_union_add_card_inter (A+{b}) ({a}+B)
  rw [inter,card_singleton,card_add_singleton,card_singleton_add] at h
  have e := card_le_card (show (A+{b}) ∪ ({a}+B) ⊆ A+B from union_subset
    (add_subset_add (Subset.refl _) (singleton_subset_iff.mpr hb))
    (add_subset_add (singleton_subset_iff.mpr ha) (Subset.refl _)))
  omega

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def edgeProduct (A : Finset G) : List (Finset G) → Finset G → ℕ
  | [], C => #(A+C)
  | B :: L, C => #(A+B) * edgeProduct B L C

/-- Equation (2.1). The list consists of the interior sets, so r is L.length + 1. -/
theorem alternating_triangle (A C : Finset G) (L : List (Finset G)) :
    (if L.length % 2 = 0 then #(A+C) else #(A-C)) * (L.map card).prod ≤
    edgeProduct A L C := by
  induction L generalizing A with
  | nil => simp [edgeProduct]
  | cons B L ih =>
    have hh := ih B
    rw [List.map_cons,List.prod_cons,edgeProduct,List.length_cons,← mul_assoc]
    by_cases hp : L.length % 2 = 0
    · rw [if_pos hp] at hh
      rw [if_neg (show ¬ (L.length+1)%2 = 0 by omega)]
      have h := ruzsa_triangle_inequality_sub_add_add A B C
      rw [add_comm C B] at h
      exact (Nat.mul_le_mul_right _ h).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hh)
    · rw [if_neg hp] at hh
      rw [if_pos (show (L.length+1)%2 = 0 by omega)]
      have h := ruzsa_triangle_inequality_add_sub_add C B A
      rw [add_comm C A,add_comm B A,mul_comm #B,mul_comm #(B-C)] at h
      exact (Nat.mul_le_mul_right _ h).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hh)

/-- Case 1 of Lemma 2.1, with both signs retained. -/
theorem three_pairs (A B C D : Finset G) (p : ℕ)
    (hAB : #(A+B) ≤ p) (hBC : #(B+C) ≤ p) (hBD : #(B+D) ≤ p)
    (hCD : #(C+D) ≤ p) :
    #(A-D) * #B ≤ p*p ∧ #(A+D) * (#B * #C) ≤ p*(p*p) := by
  have u := alternating_triangle A D [B]
  have v := alternating_triangle A D [B,C]
  simp [edgeProduct] at u v
  exact ⟨u.trans (Nat.mul_le_mul hAB hBD),v.trans (Nat.mul_le_mul hAB (Nat.mul_le_mul hBC hCD))⟩

theorem two_pairs (A B : Finset G) (p : ℕ) (hab : #(A+B) ≤ p) :
    #(B-B) * #A ≤ p*p := by
  rw [add_comm] at hab
  exact (ruzsa_triangle_inequality_sub_add_add B A B).trans (Nat.mul_le_mul hab hab)

omit [AddCommGroup G] in
theorem additive_meet {S T U : Finset G} (hs : S ⊆ U) (ht : T ⊆ U)
    (h : #U < #S + #T) : (S ∩ T).Nonempty := by
  have := card_le_card (union_subset hs ht)
  have := card_union_add_card_inter S T
  exact card_pos.mp (by omega)

theorem additive_diff_inclusion {X Y : Finset G} (h : #(X+Y) < 2 * #X) : Y-Y ⊆ X-X := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
  obtain ⟨t,ht⟩ := additive_meet (add_subset_add (Subset.refl X) (singleton_subset_iff.mpr ha))
    (add_subset_add (Subset.refl X) (singleton_subset_iff.mpr hb))
    (by rw [card_add_singleton,card_add_singleton]; omega)
  obtain ⟨u,hu,i,hi,he⟩ := mem_add.mp (mem_inter.mp ht).1
  obtain ⟨v,hv,j,hj,hf⟩ := mem_add.mp (mem_inter.mp ht).2
  rw [mem_singleton.mp hi] at he
  rw [mem_singleton.mp hj] at hf
  exact mem_sub.mpr ⟨v,hv,u,hu,by
    rw [sub_eq_sub_iff_add_eq_add, add_comm v b, add_comm b v, add_comm a u, he, hf]⟩

def overlap (X : Finset G) (a : G) := X ∩ (X+{a})

theorem large_overlap {X Y : Finset G} (h : 2 * #(X+Y) < 3 * #X)
    {a : G} (ha : a ∈ Y-Y) : #X < 2 * #(overlap X a) := by
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_sub.mp ha
  let I := (X+{b}) ∩ (X+{c})
  have sub : I + {-c} ⊆ overlap X (b-c) := by
    intro t ht
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp ht
    rw [mem_singleton.mp hv]
    obtain ⟨x,hx,i,hi,he⟩ := mem_add.mp (mem_inter.mp hu).1
    obtain ⟨y,hy,j,hj,hf⟩ := mem_add.mp (mem_inter.mp hu).2
    rw [mem_singleton.mp hi] at he
    rw [mem_singleton.mp hj] at hf
    refine mem_inter.mpr ⟨by simpa [← hf] using hy,?_⟩
    rw [← he,add_assoc,← sub_eq_add_neg]
    exact add_mem_add hx (mem_singleton_self _)
  have u := card_le_card sub
  rw [card_add_singleton] at u
  have v := card_union_add_card_inter (X+{b}) (X+{c})
  rw [card_add_singleton,card_add_singleton] at v
  have w := card_le_card (union_subset (add_subset_add (Subset.refl X)
    (singleton_subset_iff.mpr hb)) (add_subset_add (Subset.refl X) (singleton_subset_iff.mpr hc)))
  unfold I at u
  omega

/-- Common-difference subgroup used in Lemma 2.2. -/
theorem small_sum_subgroup {X Y : Finset G} (h0 : 0 ∈ Y)
    (hx : 2 * #(X+Y) < 3 * #X) (hy : 2 * #(X+Y) < 3 * #Y) :
    ∃ H : AddSubgroup G, (H : Set G) = ↑(Y-Y) ∧ (Y : Set G) ⊆ H ∧ Y-Y = X-X ∧
      #(Y-Y) ≤ 2 * #X := by
  have e : Y-Y = X-X := Subset.antisymm (additive_diff_inclusion (by omega))
    (additive_diff_inclusion (by rw [add_comm]; omega))
  have hsub : ∀ a ∈ Y-Y, ∀ b ∈ Y-Y, a-b ∈ Y-Y := by
    intro a ha b hb
    have h₁ := large_overlap hx ha
    have h₂ := large_overlap hx hb
    obtain ⟨t,ht⟩ := additive_meet (show overlap X a ⊆ X from inter_subset_left)
      (show overlap X b ⊆ X from inter_subset_left) (by omega)
    obtain ⟨u,hu,i,hi,he⟩ := mem_add.mp (mem_inter.mp (mem_inter.mp ht).1).2
    obtain ⟨v,hv,j,hj,hf⟩ := mem_add.mp (mem_inter.mp (mem_inter.mp ht).2).2
    rw [mem_singleton.mp hi] at he
    rw [mem_singleton.mp hj] at hf
    rw [e]
    exact mem_sub.mpr ⟨v,hv,u,hu,by rw [sub_eq_sub_iff_add_eq_add,add_comm a u,he,hf]⟩
  have hz : 0 ∈ Y-Y := by simpa using sub_mem_sub h0 h0
  have neg : ∀ a ∈ Y-Y, -a ∈ Y-Y := fun a h => by simpa using hsub _ hz a h
  let H : AddSubgroup G := {
    carrier := ↑(Y-Y)
    zero_mem' := hz
    neg_mem' := fun {a} ha => neg a ha
    add_mem' := fun {a b} ha hb => by
      change a+b ∈ Y-Y
      simpa using hsub a ha (-b) (neg b hb)
  }
  refine ⟨H, rfl, fun a ha => ?_, e, ?_⟩
  · change a ∈ Y-Y
    simpa using sub_mem_sub (show a ∈ Y from ha) h0
  · rw [e]
    have ht : ∑ a ∈ X-X, #(overlap X a) ≤ #X * #X := by
      rw [← card_sigma,← card_product]
      apply card_le_card_of_injOn (fun w : Σ _ : G, G => (w.2,w.2-w.1))
      · intro w hw
        obtain ⟨_,hm⟩ := mem_sigma.mp hw
        obtain ⟨ht,hj⟩ := mem_inter.mp hm
        obtain ⟨u,hu,i,hi,he⟩ := mem_add.mp hj
        exact mem_product.mpr ⟨ht,by rw [mem_singleton.mp hi] at he; simpa [← he] using hu⟩
      · rintro ⟨a,t⟩ _ ⟨b,u⟩ _ he
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl,hb⟩ := he
        rw [sub_right_inj.mp hb]
    have hw := sum_le_sum (s := X-X) (f := fun _ => #X) (g := fun a => 2*#(overlap X a))
      (fun a ha => (large_overlap hx (show a ∈ Y-Y by rwa [e])).le)
    rw [← Finset.mul_sum, sum_const, smul_eq_mul] at hw
    have pos : 0 < #X := by omega
    exact Nat.le_of_mul_le_mul_right
      (by rw [mul_assoc]; exact hw.trans (Nat.mul_le_mul_left _ ht)) pos
end CycleLengths
