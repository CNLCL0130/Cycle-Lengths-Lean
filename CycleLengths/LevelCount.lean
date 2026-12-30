import CycleLengths.Barriers
namespace CycleLengths.Example
open Finset SimpleGraph
variable {n a b i j k l x y z m s r p u : ℕ} {f h : ℕ → ℕ} {R : ℕ → ℕ → Prop}
  {G : SimpleGraph (Fin (n+1))} {C : RingOrder G l}

def Grade (n : ℕ) (R : ℕ → ℕ → Prop) (h : ℕ → ℕ) :=
  ∀ i j, i ≤ n → j ≤ n → R i j → h i+1=h j ∨ h j+1=h i

lemma Grade.path (v : Grade n R h) (u : StepsIn R f k) (b : ∀ i, f i ≤ n) :
    h (f k) ≤ h (f 0)+k ∧ h (f 0) ≤ h (f k)+k ∧
      (h (f 0)+k)%2=h (f k)%2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := ih (fun _ m => u _ (by omega))
    rcases u k (by omega) with l|l
    · have := v _ _ (b _) (b _) l;omega
    have := v _ _ (b _) (b _) l;omega

lemma Tour.card (v : Tour n l f) : l ≤ n+1 := by
  have u : (range l).image f ⊆ range (n+1) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (v.fit _))
  have z := card_le_card u
  rwa [card_image_of_injOn (fun _ x _ y => v.inj _ _ (mem_range.mp x) (mem_range.mp y)),
    card_range,card_range] at z

theorem cycle_bound (b : BoundedBlocks n r R) (v : Grade n R h) (s : h 0=0)
    (e : l ∈ spectrum (graph n R)) :
    (4 ≤ l ∧ l ≤ r ∧ l%2=0) ∨ (h n+1 ≤ l ∧ l ≤ n+1 ∧ l%2=(h n+1)%2) := by
  obtain ⟨_,q,u,rfl⟩ := mem_spectrum.mp e
  obtain ⟨f,z,a⟩ := tour_split (RingOrder.ofCycle u)
  have := z.pos
  rcases a with ⟨t,w⟩|⟨t,w⟩
  · have l := v.path t z.fit
    rw [← w] at l
    have := b.count t z w
    left;omega
  have l := v.path t z.fit
  have := z.card
  right
  rcases w with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c,s] at l <;> omega

lemma in_ladder (a : n+1 ≤ l+2*s) (b : l ≤ n+1) (c : l%2=(n+1)%2) :
    l ∈ ladder (n+1) s :=
  mem_image.mpr ⟨(n+1-l)/2,mem_range.mpr (by omega),by omega⟩
end CycleLengths.Example
