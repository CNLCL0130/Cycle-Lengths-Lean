import CycleLengths.Outer
namespace CycleLengths.Segment
universe u
open SimpleGraph Finset Mesh Raise
variable {V : Type*} {G : SimpleGraph V} {n B k m M D L e K t d : ℕ}
  {P : Segment G n} {C : Row} {A : ℕ → ℕ} {E : ℕ → Row} {β : ℚ}

lemma leaf_error {a b x N : ℕ}
    (u : k*a ≤ (m+1)*N+k*x)
    (v : k*x ≤ k*b+(2*m+3)*N+k*(t*(10*B+4)+(2*(N/k)+B))) :
    k*a ≤ k*(b+(10*t+1)*(B+1))+(3*m+6)*N := by
  have z := Nat.mul_div_le N k
  have count : t*(10*B+4)+B ≤ (10*t+1)*(B+1) := by
    linarith
  linarith [Nat.mul_le_mul_left k count]

lemma scale_error {a b c N : ℕ} (p : 0<d) (kp : 0<k)
    (size : d*c ≤ k) (le : k*a ≤ k*b+c*N) : a ≤ b + N/d := by
  have v : k*(a-b) ≤ c*N := by rw [Nat.mul_sub];omega
  have z : (a-b)*d ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ kp
    rw [← Nat.mul_assoc]
    apply (Nat.mul_le_mul_right d v).trans
    rw [Nat.mul_comm (c*N),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ size
  have := (Nat.le_div_iff_mul_le p).mpr z
  omega

theorem Earlier.global (c : P.Earlier C E) (sz : #C ≤ m)
    (r : P.Reserve (C.biUnion E) A B)
    (o : Outer k m M D L e K t β) (large : t*(cutoff k m M L e K + 1) ≤ n+1)
    (p : 0<d) (size : d*(3*m+6) ≤ k) :
    ∃ F, Budget.Family F (Ico (A n) n) ∧ #F ≤ t*K ∧
      #(C.biUnion E) ≤ Budget.total P.savings F+(n+1)/d+(10*t+1)*(B+1) := by
  obtain ⟨T,Z,tile,sub,z,l,b,cl,miss,lost⟩ := o.divide sz E large
  obtain ⟨F,f,cap,le⟩ := c.combine sz o.u tile sub z l b cl miss r
  have count : k*#(C.biUnion E) ≤ (m+1)*(n+1)+k*(∑ J ∈ Z, #(J ∩ C.biUnion E)) := by
    rw [← c.count tile,← sum_sdiff sub,Nat.mul_add]
    exact Nat.add_le_add_right ((Nat.mul_le_mul_left k
      (sum_le_sum (fun J _ => card_le_card (inter_subset_left (s₁:=J) (s₂:=C.biUnion E))))).trans lost) _
  have q := scale_error p (by have := o.u.kp;omega : 0<k) size (leaf_error count le)
  exact ⟨F,f,cap,by omega⟩

/-- The marked contribution to the budget, with all dependence on the errors from
single intervals kept explicit. A further reversal of the path treats the other side. -/
theorem marked_credit (m d : ℕ) (dp : 0<d) :
    ∃ t N : ℕ, ∀ n : ℕ, N ≤ n+1 → ∀ {V : Type u} {G : SimpleGraph V} (P : Segment G n) (C : Row) (E : ℕ → Row)
      (A : ℕ → ℕ) (B : ℕ), P.Earlier C E → #C ≤ m → P.Reserve (C.biUnion E) A B →
      ∃ F, Budget.Family F (Ico (A n) n) ∧ #F ≤ t ∧
        #(C.biUnion E) ≤ Budget.total P.savings F+(n+1)/d+t*(B+1) := by
  let k := d*(3*(m+1)+6)+11
  obtain ⟨K,u⟩ := choose_parameters (k:=k) (by unfold k;omega) (Nat.succ_pos m)
  obtain ⟨t,o⟩ := outer u
  let e := 100*(4*k)*k
  refine ⟨t*K+10*t+1,t*(cutoff k (m+1) e.factorial (1000*(m+1)*k) e K+1),?_⟩
  intro n large V G P C E A B c sz r
  obtain ⟨F,f,cap,le⟩ := c.global (sz.trans (Nat.le_succ _)) r o large dp (Nat.le_add_right _ 11)
  exact ⟨F,f,by omega,le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)⟩
end CycleLengths.Segment
