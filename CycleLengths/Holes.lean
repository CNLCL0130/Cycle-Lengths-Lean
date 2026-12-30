import CycleLengths.FullResidues
namespace CycleLengths.Dense
open Finset
open scoped Pointwise
variable {ι : Type*} {I : Finset ι} {U : ι → Finset ℕ}
  {h g d t : ℕ} {A B : Finset ℕ}

lemma total_upper (r : ∀ i ∈ I, Rich g h d (U i)) : total I U ≤ #I*h := by
  simpa [total] using sum_le_sum (s:=I) (f:=fun i => top (U i)) (g:=fun _ => h)
    (fun i hi => (r _ hi).2.2.2)

lemma total_lower (r : ∀ i ∈ I, Rich g h 1 (U i)) : #I*h ≤ 2*g*total I U := by
  have u (i) (hi : i ∈ I) : h ≤ 2*g*top (U i) := by
    have sub : U i ⊆ range (top (U i)+1) := fun x hx => mem_range.mpr
      (Nat.lt_succ_of_le (le_top hx))
    have le := card_le_card sub
    rw [card_range] at le
    have := top_pos (r _ hi)
    have size := (r _ hi).2.2.1.trans (Nat.mul_le_mul_left g
      (show #(U i) ≤ 2*top (U i) by omega))
    rwa [← Nat.mul_assoc,Nat.mul_comm g] at size
  simpa [total,Finset.mul_sum] using sum_le_sum (s:=I) (f:=fun _ => h)
    (g:=fun i => 2*g*top (U i)) u

lemma sum_upper {x : ℕ} (hx : x ∈ ∑ i ∈ I, U i) : x ≤ total I U := by
  classical
  unfold total
  induction I using Finset.induction_on generalizing x with
  | empty => simpa using hx
  | @insert i I out ih =>
    rw [sum_insert out] at hx ⊢
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    exact Nat.add_le_add (le_top ha) (ih hb)

lemma grow_by_max (gp : 0<g) (r : ∀ i ∈ I, Rich g h 1 (U i))
    (ra : Rich g h 1 A) (big : 4*g ≤ #I) (mx : ∀ i ∈ I, top (U i) ≤ top A) :
    top A + #(∑ i ∈ I, U i) ≤ #(A + ∑ i ∈ I, U i) := by
  have p := top_pos ra
  letI : NeZero (top A) := ⟨p.ne'⟩
  have eq := full gp p ra.2.2.2 r mx big
  have w := residue_sum (B:=∑ i ∈ I, U i) p ra.1 (top_mem ra.1) (Subset.refl _)
  have nz : 0 ∈ residues (top A) A := mem_image.mpr ⟨0,ra.1,Nat.cast_zero⟩
  have le := card_le_card_add_left (t:=residues (top A) (∑ i ∈ I, U i))
    (show (residues (top A) A).Nonempty from ⟨0,nz⟩)
  rw [eq] at w le
  rw [card_univ,ZMod.card] at le
  omega

theorem missing (gp : 0 < g) (r : ∀ i ∈ I, Rich g h 1 (U i)) :
    total I U+1 ≤ #(∑ i ∈ I, U i)+4*g*h := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases small : #I ≤ 4*g
    · have lo := (total_upper r).trans (Nat.mul_le_mul_right h small)
      have pos := card_pos.mpr (show (∑ i ∈ I, U i).Nonempty from
        ⟨0,sum_zero (fun _ hi => (r _ hi).1)⟩)
      omega
    obtain ⟨j,hj,mx⟩ := exists_max_image I (fun i => top (U i)) (card_pos.mp (by omega))
    have sub := erase_ssubset hj
    have rr : ∀ i ∈ I.erase j, Rich g h 1 (U i) := fun _ hi => r _ (sub.1 hi)
    have l := ih _ sub rr
    have c := card_erase_add_one hj
    have w := grow_by_max gp rr (r _ hj) (by omega) (fun _ hi => mx _ (sub.1 hi))
    rw [add_comm (U j)] at w
    rw [sum_erase_add _ U hj] at w
    unfold total at l ⊢
    have eq := sum_erase_add I (fun i => top (U i)) hj
    dsimp at eq
    omega

lemma interval_inside {u v k : ℕ} (sa : A ⊆ range (u+1)) (sb : B ⊆ range (v+1))
    (ha : u+1 ≤ #A+k) (hb : v+1 ≤ #B+k)
    (p : 2*k ≤ u) (q : 2*k ≤ v) (l : 2*k ≤ t) (r : t+2*k ≤ u+v) : t ∈ A+B := by
  let J := Icc (t-v) (min t u)
  let X := J.filter fun x => x ∉ A
  let Y := J.filter fun x => t-x ∉ B
  have hx : X ⊆ range (u+1) \ A := by
    intro x h
    obtain ⟨w,e⟩ := mem_filter.mp h
    obtain ⟨m,n⟩ := mem_Icc.mp w
    exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),e⟩
  have hy : #Y ≤ #(range (v+1) \ B) := by
    apply card_le_card_of_injOn (fun x => t-x)
    · intro x h
      obtain ⟨w,e⟩ := mem_filter.mp h
      obtain ⟨m,n⟩ := mem_Icc.mp w
      exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),e⟩
    intro x hx y hy e
    have := (mem_Icc.mp (mem_filter.mp hx).1).2
    have := (mem_Icc.mp (mem_filter.mp hy).1).2
    dsimp at e
    omega
  have g := card_le_card hx
  rw [card_sdiff sa,card_range] at g
  rw [card_sdiff sb,card_range] at hy
  have sz : 2*k < #J := by rw [Nat.card_Icc];omega
  by_contra bad
  have sub : J ⊆ X ∪ Y := by
    intro i hi
    by_cases a : i ∈ A
    · refine mem_union_right _ (mem_filter.mpr ⟨hi,fun b => bad ?_⟩)
      exact mem_add.mpr ⟨i,a,t-i,b,by have := (mem_Icc.mp hi).2;omega⟩
    exact mem_union_left _ (mem_filter.mpr ⟨hi,a⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega
end CycleLengths.Dense
