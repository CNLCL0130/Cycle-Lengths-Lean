import CycleLengths.PackedRows
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {ι : Type*} [DecidableEq ι] {F A B : Finset ι} {m k t n w : ℕ} {x : ι → ℕ}

def EarlierAll (x : ι → ℕ) (A B : Finset ι) := ∀ i ∈ A, ∀ j ∈ B, x i < x j

lemma first_set (v : Set.InjOn x ↑F) (h : m ≤ #F) :
    ∃ A ⊆ F, #A=m ∧ EarlierAll x A (F \ A) := by
  induction m generalizing F with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [EarlierAll]⟩
  | succ m ih =>
    obtain ⟨i,hi,l⟩ := exists_min_image F x (card_pos.mp (by omega))
    have sub := F.erase_subset i
    have sz := card_erase_add_one hi
    obtain ⟨A,a,b,c⟩ := ih (F:=F.erase i) (v.mono (coe_subset.mpr sub)) (by omega)
    have ne : i ∉ A := fun z => (mem_erase.mp (a z)).1 rfl
    refine ⟨insert i A,insert_subset hi (Subset.trans a sub),by rw [card_insert_of_not_mem ne,b],?_⟩
    intro j hj k hk
    obtain ⟨t,u⟩ := mem_sdiff.mp hk
    simp only [mem_insert,not_or] at u
    rcases mem_insert.mp hj with rfl|m
    · exact lt_of_le_of_ne (l _ t) (fun e => u.1 (v t hi e.symm))
    exact c _ m _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨u.1,t⟩,u.2⟩)

lemma end_sets (v : Set.InjOn x ↑F) (h : 2*m < #F) :
    ∃ A ⊆ F, ∃ B ⊆ F, #A=m ∧ #B=m ∧ EarlierAll x A (F \ (A ∪ B)) ∧
      EarlierAll x (F \ (A ∪ B)) B ∧ EarlierAll x A B := by
  obtain ⟨A,a,b,c⟩ := first_set v (show m ≤ #F by omega)
  have sub : F \ A ⊆ F := sdiff_subset
  have eq := card_sdiff_add_card_eq_card a
  obtain ⟨C,s,t,u⟩ := first_set (v.mono (coe_subset.mpr sub))
    (show #(F \ A)-m ≤ #(F \ A) by omega)
  let B := (F \ A) \ C
  have d := card_sdiff_add_card_eq_card s
  have q : F \ (A ∪ B)=C := by
    ext i
    have z : i ∈ C → i ∈ F ∧ i ∉ A := fun p => mem_sdiff.mp (s p)
    simp only [B,mem_sdiff,mem_union]
    tauto
  refine ⟨A,a,B,Subset.trans sdiff_subset sub,b,by unfold B;omega,?_,?_,?_⟩
  · rw [q];exact fun _ e _ g => c _ e _ (s g)
  · rw [q];exact u
  exact fun _ e _ g => c _ e _ (mem_sdiff.mp g).1

omit [DecidableEq ι] in
lemma two_near (v : ∀ i ∈ A, x i<n) (h : t < #A) (tp : 0<t) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ apart (x i) (x j) < unitWidth n t := by
  let k := unitWidth n t
  have kp : 0<k := unit_pos n t
  have fit (i) (hi : i ∈ A) : x i/k ∈ range t :=
    mem_range.mpr ((Nat.div_lt_iff_lt_mul kp).mpr ((v _ hi).trans_le (unit_large tp)))
  obtain ⟨i,hi,j,hj,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show #(range t)<#A by rwa [card_range]) fit
  have x₁ := Nat.mul_div_le (x i) k
  have x₂ := Nat.lt_mul_div_succ (x i) kp
  rw [Nat.mul_succ] at x₂
  have y₁ := Nat.mul_div_le (x j) k
  have y₂ := Nat.lt_mul_div_succ (x j) kp
  rw [Nat.mul_succ] at y₂
  rw [← e] at y₁ y₂
  exact ⟨i,hi,j,hj,ne,by change apart (x i) (x j) < k;unfold apart;omega⟩
end CycleLengths.Arrangement
