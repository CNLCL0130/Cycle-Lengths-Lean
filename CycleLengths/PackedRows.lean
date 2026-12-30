import CycleLengths.RawSides
import CycleLengths.SmoothStock
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {T A M : Row} {f : ℕ → ℕ} {n d r k K : ℕ}

def hits (T : Row) (f : ℕ → ℕ) (M : Row) := (T ∩ M) ∪ heads T f M
lemma hits_width (T f M) : #(hits T f M) ≤ Shorten.width T f M := arrow_budget T f M
lemma hits_iff {i : ℕ} : i ∈ hits T f M ↔ i ∈ T ∧ (i ∈ M ∨ f i ∈ M) := by
  simp only [hits,mem_union,mem_inter,heads,mem_filter,and_or_left]

lemma no_mark (sub : A ⊆ T) :
    ∀ i ∈ A \ hits T f M, lowSite T f i ∉ M ∧ highSite T f i ∉ M := by
  intro i hi
  obtain ⟨t,h⟩ := mem_sdiff.mp hi
  have v : i ∉ M ∧ f i ∉ M := not_or.mp (fun e => h (hits_iff.mpr ⟨sub t,e⟩))
  have e : edge (lowSite T f i) (highSite T f i)=arrow f i := site_edge T f (i,false)
  rcases edge_eq.mp e with ⟨l,u⟩|⟨l,u⟩ <;> rw [l,u]
  · exact v
  exact v.symm

def families (A : Row) (C : ℕ → Tile) := A.image fun i => (C i).1
def capacity (n k r : ℕ) := unitWidth (2*(n+1)) k+2*r

def RawPacking (n : ℕ) (T : Row) (f : ℕ → ℕ) (M : Row) (d r k : ℕ) :=
  d ≤ k ∧ ∃ A B C L R U V O, Raw n (capacity n k r) T f M A C L R U V O ∧
    B ⊆ T ∧ Disjoint A B ∧ (∀ i ∈ B, room k d * (highEnd T f i-lowEnd T f i)<2*(n+1)) ∧
    #(A.image C) ≤ 3*k ∧ (d*(#(families A C)+1))^2 ≤ k ∧
    d*#(T \ (A ∪ B)) ≤ 18*(n+1)+d*(#M*(r+1))

theorem packed_rows (p : Packed (n+1) T f M d r K) (u : Arrows (n+1) T f)
    (cap : ∀ i, #(heads T f {i}) ≤ r) (hd : 0<d) :
    ∃ k ≤ K, RawPacking n T f M d r k := by
  obtain ⟨k,small,lo,A,s,B,t,e,w,l,C,z,g,m,b⟩ := p
  let S := A \ hits T f M
  let D := ticks (2*(n+1)) k
  let Q := boxes T f C D
  have ss : S ⊆ A := sdiff_subset
  obtain ⟨O,a⟩ := z.inside
  have v : Separated S C (lowEnd T f) (highEnd T f) O D r :=
    fun _ hi _ hj => a _ (ss hi) _ (ss hj)
  have raw := raw_sides u cap (Subset.trans ss s) (narrow (hd.trans_le lo) _) (z.outside.sub ss) v
    (no_mark s) (fun _ hi _ hj => m _ (ss hi) _ (ss hj)) (fun _ hi _ hj => b _ (ss hi) _ (ss hj))
  refine ⟨k,small,lo,S,B,Q,_,_,_,_,O,raw,t,e.mono_left ss,l,?_,?_,?_⟩
  · have q := z.pairs
    have h := ticks_bound (2*(n+1)) k
    have g₁ : #(A.image C)+1 ≤ d*(#(A.image C)+1) := Nat.le_mul_of_pos_left _ hd
    have g₂ := Nat.le_self_pow (show 2 ≠ 0 by decide) (d*(#(A.image C)+1))
    exact (card_le_card (image_subset_image ss)).trans (q.trans (by omega))
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left d
      (Nat.succ_le_succ (card_le_card (image_subset_image (f:=C) ss)))) 2).trans g
  have sub : T \ (S ∪ B) ⊆ (T \ (A ∪ B)) ∪ hits T f M := by
    intro i hi
    simp only [S,mem_sdiff,mem_union] at hi ⊢
    tauto
  have loss := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((hits_width _ _ _).trans (width_budget T f M cap)) _))
  have q := Nat.mul_le_mul_left d loss
  rw [Nat.mul_add] at q
  omega
end CycleLengths.Arrangement
