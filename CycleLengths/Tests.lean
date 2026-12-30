import CycleLengths.Halves
import CycleLengths.Uniform

namespace CycleLengths.Raise
open Finset Mesh
open scoped Pointwise
variable {ι : Type*} {I A : Finset ι} {V U : ι → Row} {X H Y : Row} {m D d : ℕ}

def tests (D : ℕ) (X : Row) : Finset Row :=
  (range (D+1) ×ˢ range D).image (fun t => lane (t.2 : ZMod t.1) X)

lemma tests_size (D : ℕ) (X : Row) : #(tests D X) ≤ (D+1)*D := by
  apply card_image_le.trans
  rw [card_product,card_range,card_range]

lemma tests_mem (X : Row) (dp : 0<d) (bound : d ≤ D) (r : ZMod d) :
    lane r X ∈ tests D X := by
  letI : NeZero d := ⟨dp.ne'⟩
  exact mem_image.mpr ⟨(d,r.val),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le bound),
    mem_range.mpr ((ZMod.val_lt r).trans_le bound)⟩,
    congrArg (fun a => lane a X) (ZMod.natCast_zmod_val r)⟩

def choices (V U : ι → Row) (i : ι) := insert 0 (V i+U i)
def sums (X : Row) (V U : ι → Row) (A : Finset ι) := X + ∑ i ∈ A, choices V U i

lemma sums_sub (X : Row) (V U : ι → Row) (A : Finset ι) : X ⊆ sums X V U A := by
  have nz := Dense.sum_zero (I:=A) (U:=choices V U) (fun i _ => mem_insert_self _ _)
  intro x hx
  simpa using add_mem_add hx nz

lemma sums_next [DecidableEq ι] (X : Row) (V U : ι → Row) {i : ι} (hi : i ∉ A) :
    sums X V U A ⊆ sums X V U (insert i A) ∧
    sums X V U A + V i + U i ⊆ sums X V U (insert i A) := by
  have eq : sums X V U (insert i A) = sums X V U A + choices V U i := by
    rw [sums,sum_insert hi,add_comm (choices V U i),← add_assoc,sums]
  rw [eq,add_assoc]
  constructor
  · intro x hx
    simpa using add_mem_add hx (mem_insert_self (0:ℕ) (V i+U i))
  exact add_subset_add_left (subset_insert _ _)

def layers (X : Row) (V U : ι → Row) (I : Finset ι) : Finset Row :=
  I.powerset.biUnion fun A => insert (sums X V U A) (I.image fun i => sums X V U A + V i)

def trials (D : ℕ) (X : Row) (V U : ι → Row) (I : Finset ι) :=
  (layers X V U I).biUnion (tests D)

lemma trials_size (X : Row) (V U : ι → Row) (D : ℕ) (sz : #I ≤ m) :
    #(trials D X V U I) ≤ 2^m*(m+1)*((D+1)*D) := by
  apply (card_biUnion_le_card_mul _ _ _ (fun _ _ => tests_size D _)).trans
  apply Nat.mul_le_mul_right
  apply (card_biUnion_le_card_mul _ _ (m+1) ?_).trans
  · rw [card_powerset]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) sz)
  intro A _
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans sz) _)

lemma stages (X : Row) (V U : ι → Row) (sub : A ⊆ I) :
    sums X V U A ∈ layers X V U I ∧ ∀ i ∈ I, sums X V U A + V i ∈ layers X V U I :=
  ⟨mem_biUnion.mpr ⟨_,mem_powerset.mpr sub,mem_insert_self _ _⟩,
    fun _ h => mem_biUnion.mpr ⟨_,mem_powerset.mpr sub,mem_insert_of_mem (mem_image_of_mem _ h)⟩⟩

lemma trial_regular {L : ℕ} {β : ℚ} (reg : ∀ Z ∈ trials D X V U I, Regular Z H β L)
    (mem : Y ∈ layers X V U I) (dp : 0<d) (bd : d ≤ D) (r : ZMod d) :
    Regular (lane r Y) H β L :=
  reg _ (mem_biUnion.mpr ⟨Y,mem,tests_mem Y dp bd r⟩)

lemma err_mono (H : Row) (sub : X ⊆ Y) : Budget.err Y H ≤ Budget.err X H := by
  have h (j : ℕ) : Budget.missing Y H j ≤ Budget.missing X H j :=
    card_le_card (filter_subset_filter _ (sdiff_subset_sdiff (Subset.refl _) sub))
  exact min_le_min (h 0) (h 1)
end CycleLengths.Raise
