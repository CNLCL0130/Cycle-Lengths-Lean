import CycleLengths.KeptLeaves
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G n} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

variable {p q : ℕ → ℕ}

lemma error_room (s : 0<d) (l : 12*d ≤ n) : n/(2*d)+6 ≤ n/d := by
  have b : 6 ≤ n/(2*d) := (Nat.le_div_iff_mul_le (by omega : 0<2*d)).mpr (by omega)
  have := div_scale n 2 d s
  omega

theorem marked_cut [Fintype V] (dp : 0<d) (high : 12*d ≤ n+1)
    (len : 16 ≤ n+1) (c : Closes Q)
    (o : OnPath Q T M P q m) (rule : CountRule.{v} m (2*d) t a)
    (v : Change Q T M P f (2*d) t a N E Y h j l g)
    (mass : n+1 ≤ #T+#P+x+#M) (first : y ≤ #(rootSet P q)+1) :
    MarkedData (n+1) #(spectrum G) y x #M ((n+1)/d) := by
  have r := v.order
  have hN : 2 ≤ N.length := by omega
  have eq : N.length-1+1=N.length := by omega
  obtain ⟨w,nz⟩ := seats_of_change v o
  obtain ⟨R,L,e,p₁,p₂⟩ := both_cuts rule v.suitable (c.path v.path) (by omega) v.scheme w nz
  rw [eq] at p₁ p₂
  have early := more_cycles v c hN
  have cost := v.loss
  have mark := root_bound v o
  have b := error_room dp high
  have := v.path.size
  have : N.length/(2*d) ≤ (n+1)/(2*d) := Nat.div_le_div_right (by omega)
  let z := #(rootSet (rest P N) (pos N ∘ q))
  have all := total (G:=G) N.length
  refine ⟨#(dropped n N),large G N.length,small G N.length,small G N.length,#Y,R,L,z,
    all.le,all.le,by omega,?_,by unfold z;omega,by unfold z;omega,by unfold z;omega⟩
  unfold z
  change #(P ∩ N.toFinset)=_ at e
  omega
end CycleLengths.Cutting
