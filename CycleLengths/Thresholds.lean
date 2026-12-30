import CycleLengths.LabelStars
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G (n+1)} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

variable {p q : ℕ → ℕ}

variable {F : C.Forest} {A B : Row}

lemma marking_mass (hz : z<n+1) (s : M ⊆ F.centres) (o : B ⊆ F.centres \ M) :
    let A := F.centres \ (M ∪ B)
    n+1 ≤ #(relabel n z (F.zone A))+#(relabel n z (F.leaves M))+
      (∑ i ∈ B, F.size i)+#(relabel n z M) := by
  let A := F.centres \ (M ∪ B)
  have dis : Disjoint M B := disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (o k)).2 h)
  have l := Stars.leaves_count s
  have p := sum_sdiff (f:=F.size) (union_subset s (o.trans sdiff_subset))
  rw [sum_union dis,F.mass] at p
  dsimp only
  rw [relabel_size hz (zone_sub _ _),relabel_size hz (leaf_sub _ _),
    relabel_size hz (s.trans (filter_subset _ _)),Stars.zone_count]
  omega

def Threshold (m d r₀ N₀ : ℕ) :=
  ∀ n : ℕ, N₀ ≤ n+1 → 12*d ≤ n+1 ∧ 16 ≤ n+1 ∧
  ∀ {V : Type v} {G : SimpleGraph V} (Q : Segment G n) (T M P : Row) (f : ℕ → ℕ),
    T ⊆ range (n+1) → (∀ i ∈ T, f i ∈ T) → (∀ i, #(heads T f {i}) ≤ (n+1)/r₀) →
    (∀ i ∈ T, InnerEdge Q i (f i)) → M ⊆ range (n+1) → #M ≤ m →
    P ⊆ range (n+1) → Disjoint T P →
    ∃ t a N E Y h j l g, CountRule.{v} m (2*d) t a ∧ Change Q T M P f (2*d) t a N E Y h j l g

lemma thresholds (m d : ℕ) (dp : 0<d) : ∃ r₀ N₀ : ℕ, 0<r₀ ∧ Threshold.{v} m d r₀ N₀ := by
  obtain ⟨t,a,_,r⟩ := count_rule.{v} m (2*d) (by omega)
  obtain ⟨b,bp,w⟩ := lemma3_3.{v} (2*d) t a m (by omega)
  refine ⟨2*b,2*b+12*d+16,by omega,?_⟩
  intro n hn
  refine ⟨by omega,by omega,?_⟩
  intro V G Q T M P f fit stay cap sk sub cnt leaves dis
  have big : b*((n+1)/(2*b)+1) ≤ n+1 := by
    have x := Nat.mul_div_le (n+1) (2*b)
    rw [Nat.mul_assoc] at x
    rw [Nat.mul_add,Nat.mul_one];omega
  obtain ⟨N,E,Y,h,j,l,g,u⟩ := w n _ big Q T M P f fit stay cap sk sub cnt leaves dis
  exact ⟨t,a,_,_,_,_,_,_,_,r,u⟩
end CycleLengths.Cutting
