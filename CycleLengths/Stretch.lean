import CycleLengths.SharpFamily
namespace CycleLengths.Example
open Finset SimpleGraph
variable {n a b i j k l x y z m s r p u : ℕ} {f h : ℕ → ℕ} {R : ℕ → ℕ → Prop}
  {G : SimpleGraph (Fin (n+1))} {C : RingOrder G l}

/-- Vertices below 2r are the alternating parts of K_{r,r}. The pair
(0,2r-1) is replaced by the chain 2r-1,...,n,0. -/
def bridge (r x y : ℕ) :=
  x+1=y ∨ (x<y ∧ y<2*r ∧ x%2 ≠ y%2 ∧ ¬(x=0 ∧ y+1=2*r))

def rise (r x : ℕ) :=
  if x=0 then 0 else if x+1<2*r then 2-x%2 else x+1-2*r+3

lemma bridge_blocks (n r : ℕ) (u : 2 ≤ r) : BoundedBlocks n (2*r) (bridge r) := by
  intro x y h b
  refine ⟨max (2*r-1) (x+1),by omega,by omega,?_⟩
  intro i j e
  unfold bridge at e;omega

lemma bridge_grade (n r : ℕ) (u : 2 ≤ r) : Grade n (bridge r) (rise r) := by
  intro i j _ _ e
  have a : i<j := by unfold bridge at e;omega
  by_cases h : i+1 ≥ 2*r
  · have := (show i+1=j by unfold bridge at e;omega)
    simp only [rise,if_neg (by omega : i ≠ 0),if_neg (by omega : j ≠ 0),
      if_neg (by omega : ¬i+1<2*r),if_neg (by omega : ¬j+1<2*r)]
    omega
  have b : j+1 ≤ 2*r ∧ i%2 ≠ j%2 ∧ ¬(i=0 ∧ j+1=2*r) := by unfold bridge at e;omega
  unfold rise;split_ifs <;> omega

lemma stretch_range (u : 6 ≤ r) (size : n+1=2*r+r^2)
    (e : l ∈ spectrum (graph n (bridge r))) :
    l ≤ 2*r ∨ r^2+4 ≤ l ∧ l ≤ r^2+2*r := by
  have z : rise r 0=0 := by simp [rise]
  have v := cycle_bound (bridge_blocks n r (by omega)) (bridge_grade n r (by omega)) z e
  have y : rise r n=r^2+3 := by unfold rise;split_ifs <;> omega
  omega

lemma stretch_count (u : 6 ≤ r) (size : n+1=2*r+r^2) :
    #(spectrum (graph n (bridge r))) ≤ 4*r := by
  have sub : spectrum (graph n (bridge r)) ⊆ range (2*r+1) ∪ Icc (r^2+4) (r^2+2*r) := by
    intro i h
    rw [mem_union,mem_range,mem_Icc]
    exact (stretch_range u size h).imp_left Nat.lt_succ_of_le
  have b := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range,Nat.card_Icc] at b;omega

lemma short_internal (u : 6 ≤ r) (size : n+1=2*r+r^2) :
    r-2 ≤ #(spectrum (graph n (bridge r))) := by
  have s : #(Ico 2 r) ≤ #(spectrum (graph n (bridge r))) := by
    apply card_le_card_of_injOn (fun i => 2*i)
    · intro i h
      obtain ⟨l,a⟩ := mem_Ico.mp h
      have o : Backbone n (bridge r) := ⟨by omega,fun _ _ => .inl rfl⟩
      let P := Cutting.originalLine o.ring
      have e := P.straight (Nat.zero_le (2*i-1)) (by omega)
      obtain ⟨p,w,b,_⟩ := e
      have g : (graph n (bridge r)).Adj (P.v 0) (P.v (2*i-1)) :=
        adjacent (Nat.zero_le _) (by omega) (by omega) (.inr (by omega))
      rw [mem_spectrum,show 2*i=p.length+1 by omega]
      exact close w g (by omega)
    intro i _ j _ e
    dsimp at e;omega
  rwa [Nat.card_Ico] at s
end CycleLengths.Example
