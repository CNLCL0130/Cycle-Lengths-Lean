import CycleLengths.StartDistances
namespace CycleLengths.Shorten
open Finset Mesh
variable {A B T Z : Row} {f : ℕ → ℕ} {p n r q d m a : ℕ} {M E : Row}

def meshLimit (Q : Row) (d : ℕ) := d*Q.sup (fun p => Plan.endSize p d)+
  Q.sup (fun p => stretchBound p d)+Q.sup (fun p => scaleEnd p d)+
  Q.sup (fun p => Plan.maxCount p d)+Q.sup id+1

lemma limits (Q : Row) (d : ℕ) :
    d*Q.sup (fun p => Plan.endSize p d) ≤ meshLimit Q d ∧
    ∀ p ∈ Q, stretchBound p d ≤ meshLimit Q d ∧ scaleEnd p d ≤ meshLimit Q d ∧
    Plan.maxCount p d ≤ meshLimit Q d ∧ p ≤ meshLimit Q d := by
  unfold meshLimit
  refine ⟨by omega,?_⟩
  intro p hp
  have h := le_sup (f:=fun p => stretchBound p d) hp
  have i := le_sup (f:=fun p => scaleEnd p d) hp
  have j := le_sup (f:=fun p => Plan.maxCount p d) hp
  have k : p ≤ Q.sup id := le_sup (f:=id) hp
  dsimp only at h i j
  omega

/-- The geometric alternative in the proof of Lemma 3.11. N is the
number of original symbol slots after padding. The degree margin r and the
positions of marks and exclusions are specified after the mesh bound K. -/
theorem find_triples (d m a : ℕ) (hd : 0<d) :
    ∃ K : ℕ, 0<K ∧ ∀ n r : ℕ, 0<n → K*(2*r+1) ≤ 2*n →
    ∀ Z f, Arrows n Z f → ∀ M E : Row, #M ≤ m → d*#E ≤ 2*n →
      (∃ k ≤ K, BoxPacking Z (lowEnd Z f) (highEnd Z f) M (2*n) d r k) ∨
      ∃ p ≤ K, a<p ∧ scaleEnd p d ≤ K ∧
        ∃ A B T, StartData Z f M E p d r (2*n) A B T := by
  obtain ⟨Q,w⟩ := Plan.finite_choice ℕ d m a hd
  let K := meshLimit Q d
  refine ⟨K,Nat.succ_pos _,?_⟩
  intro n r hn rad Z f m₀ M E sm se
  have g := limits Q d
  obtain ⟨p,hp,pa,l⟩ := w (2*n) r (by omega) _ _ _ m₀.sorted
    (fun _ _ => min_le_max) M E sm se ((Nat.mul_le_mul_right _ g.1).trans rad)
  obtain ⟨u,v,b,c⟩ := g.2 p hp
  rcases l with ⟨k,kl,j⟩|q
  · exact .inl ⟨k,kl.trans b,j⟩
  exact .inr ⟨p,c,pa,v,start_data (by omega) hd ((Nat.mul_le_mul_right _ u).trans rad) m₀.sorted q⟩

lemma StartData.large_square (w : StartData Z f M E p d r n A B T)
    (i) (hi : i ∈ T) :
    let D := ticks n (Plan.endSize p d)
    n ≤ (Plan.endSize p d+1)^2*d*#(cluster A (targets (lowEnd Z f) (highEnd Z f) (level D)) i) := by
  have g := w.ready.rich _ (w.starts.sub (w.starts.use hi))
  exact g.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (ticks_bound _ _)) _)))

lemma scale_size (hp : 0<p) (d : ℕ) : 0<scaleEnd p d ∧ Plan.endSize p d ≤ scaleEnd p d := by
  have q : 0<Plan.endSize p d := hp.trans_le (Plan.first _ _ _).1
  have s := (deep_bounds q (2*d)).2.1
  exact ⟨q.trans_le s,s⟩
end CycleLengths.Shorten
