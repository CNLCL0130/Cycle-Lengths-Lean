import CycleLengths.PackingAlternative
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι : Type*} {S A : Finset ι} {n d p q u : ℕ} {X Y : ι → ℕ}
  {C D : Row} {i j : ι} {z : ι → Bool}

def deep (p d : ℕ) := p*(4*d*((p+1)^3*(3*4^4))+1)

lemma deep_bounds (hp : 0<p) (d : ℕ) :
    p ∣ deep p d ∧ p ≤ deep p d ∧ 4*d*((p+1)^3*(3*4^4)) ≤ deep p d :=
  ⟨dvd_mul_right _ _,Nat.le_mul_of_pos_right _ (Nat.succ_pos _),
   (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hp)⟩

lemma deep_clear (hp : 0<p) (h : deep p d ≤ n) :
    2*d*cellCost (ticks n p) (unitWidth n (deep p d)) ≤ n := by
  obtain ⟨_,a,b⟩ := deep_bounds hp d
  have q : (#(ticks n p)+1)^3*(3*4^4) ≤ (p+1)^3*(3*4^4) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ (ticks_bound n p)) 3)
  have c := (Nat.mul_le_mul_left (4*d) q).trans b
  have y := (Nat.mul_le_mul_right _ c).trans (unit_small (hp.trans_le a) h)
  unfold cellCost;linarith

lemma start_count {k m : ℕ} (h : 0<n) (kp : 0<k) (ks : k ≤ n)
    (size : n ≤ 2*d*((k+1)*m)) :
    2*unitWidth n k+1<24*d*m := by
  have a : n ≤ 4*d*(k*m) := by
    have v := Nat.mul_le_mul_left (2*d) (Nat.mul_le_mul_right m (show k+1 ≤ 2*k by omega))
    linarith
  apply Nat.lt_of_mul_lt_mul_left (a:=k)
  linarith [unit_small kp ks]

def chosen (X Y : ι → ℕ) (z : ι → Bool) (i : ι) := endpoint X Y (i,z i)

lemma Matching.chosen_lt (m : Matching S X Y n) (z : ι → Bool) (h : i ∈ S) :
    chosen X Y z i < n := endpoint_fit m (direction h (z i))

theorem many_starts [DecidableEq ι] (hp : 0<p) (size : deep p d ≤ n)
    (m : Matching S X Y n) (large : n ≤ d*#S) (z : ι → Bool) :
    let D := ticks n (deep p d)
    ∃ T ⊆ S, 2*unitWidth n (deep p d)+1 < 24*d*#T ∧
      ∀ i ∈ T, ∀ j ∈ T, level D (chosen X Y z i)=level D (chosen X Y z j) ∧
        Pivot S X Y (ticks n p) D (i,z i) (j,z j) := by
  intro D
  obtain ⟨a,b,_⟩ := deep_bounds hp d
  have k := hp.trans_le b
  have pos := k.trans_le size
  obtain ⟨A,s,c,g⟩ := clear_mixed m (Plan.refine_ticks hp k a n) (narrow k n)
  have l : n ≤ 2*d*#A := by
    have v := (Nat.mul_le_mul_left (2*d) c).trans (deep_clear hp size)
    have h := congrArg (fun r => 2*d*r) (card_sdiff_add_card_eq_card s)
    dsimp only at h;rw [Nat.mul_add] at h
    linarith
  have ne := card_pos.mp (Nat.pos_of_mul_pos_left (pos.trans_le l))
  let f := fun i => level D (chosen X Y z i)
  obtain ⟨i,_,h⟩ := rich_fiber A f ne
  have sub : cluster A f i ⊆ A := filter_subset _ _
  refine ⟨_,Subset.trans sub s,start_count pos k size (l.trans (Nat.mul_le_mul_left _ (h.trans ?_))),?_⟩
  · apply Nat.mul_le_mul_right
    have v : A.image f ⊆ range (deep p d+1) := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.lt_succ_of_le ((level_le _ _).trans (ticks_bound _ _)))
    simpa only [card_range] using card_le_card v
  intro j hj e he
  have eq := (mem_filter.mp hj).2.trans (mem_filter.mp he).2.symm
  exact ⟨eq,g _ (direction (sub hj) _) _ (direction (sub he) _) eq⟩

lemma same_targets {e f : Bool} (a : level C (X i)<level C (Y i)) (b : level C (X j)<level C (Y j))
    (u : startCell X Y C (i,e)=startCell X Y C (j,f)) (v : endCell X Y C (i,e)=endCell X Y C (j,f)) :
    e=f ∧ targets X Y (level C) i = targets X Y (level C) j := by
  cases e <;> cases f <;> simp [targets,endCell,startCell,opposite,endpoint] at * <;> omega
end CycleLengths.Shorten
