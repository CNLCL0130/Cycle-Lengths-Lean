import CycleLengths.SmallSteps
namespace CycleLengths.Shorten
open Finset Mesh Raise
variable {α : Type*} {a b : α} {n k c d δ i s t : ℕ} {R : α → Row} {P : ℕ → α → Prop}

def Supplies (R : α → Row) (P : ℕ → α → Prop) (δ k i : ℕ) (a : α) :=
  ∃ (U : ℕ → ℕ → Prop) (D : Row) (H : ℕ), δ ≤ H ∧
  Two U 1 ∧ (∀ x ∈ D, Two U x) ∧ (∀ x ∈ D, x ≤ H) ∧ 2*H+1<k*#D ∧
  ∀ x y, U x y → ∃ b, P (i+1) b ∧ ∃ z, slide z (slide x (R a) ∪ slide y (R a)) ⊆ R b

lemma Supplies.grow (h : Supplies R P δ k i a) (ne : (R a).Nonempty)
    (bad : ¬ Smooth (R a) d δ) :
    ∃ b, P (i+1) b ∧ #(R a)<#(R b) ∧ #(R a)+6*k*d*#(R a)<6*k*d*#(R b) := by
  obtain ⟨U,D,H,le,one,gen,short,dense,next⟩ := h
  have failure : ¬∀ x y, U x y → 6*k*d*dist (R a) x y ≤ #(R a) := by
    intro good
    have v := smooth_of_small ne one gen short dense good
    exact bad ⟨ne,fun _ l => v.2 _ (l.trans le)⟩
  push_neg at failure
  obtain ⟨x,y,e,big⟩ := failure
  obtain ⟨b,hb,z,u⟩ := next _ _ e
  have w := card_le_card u
  rw [slide_size,double_size] at w
  have v := Nat.mul_le_mul_left (6*k*d) w
  rw [Nat.mul_add] at v
  have p : 0<dist (R a) x y := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt big)
  exact ⟨b,hb,by omega,by omega⟩

/-- Uniform termination for a state including the already excluded intervals.
At most 6kdc additions suffice if the initial number of choices is at least n/c. -/
theorem smooth_growth (init : P 0 a) (ne : (R a).Nonempty) (size : n ≤ c*#(R a))
    (cap : ∀ i ≤ 6*k*d*c, ∀ b, P i b → #(R b) ≤ n)
    (ready : ∀ i < 6*k*d*c, ∀ b, P i b → Supplies R P δ k i b) (kp : 0<k) (dp : 0<d) :
    ∃ i ≤ 6*k*d*c, ∃ b, P i b ∧ #(R a) ≤ #(R b) ∧ Smooth (R b) d δ := by
  let q := 6*k*d
  have qp : 0<q := Nat.mul_pos (by omega) dp
  by_contra! no
  have step (i) (hi : i ≤ q*c) :
      ∃ b, P i b ∧ #(R a) ≤ #(R b) ∧ (q+i)*#(R a) ≤ q*#(R b) := by
    induction i with
    | zero => exact ⟨a,init,le_rfl,by simp⟩
    | succ i ih =>
      obtain ⟨b,hb,v,z⟩ := ih (by omega)
      have y := card_pos.mp ((card_pos.mpr ne).trans_le v)
      obtain ⟨b',p,w,r⟩ := (ready i hi b hb).grow y (no i (by exact le_trans (Nat.le_succ _) hi) b hb v)
      change #(R b)+q*#(R b)<q*#(R b') at r
      rw [show q+(i+1)=q+i+1 by omega,Nat.succ_mul]
      exact ⟨b',p,v.trans w.le,by omega⟩
  obtain ⟨b,hb,_,v⟩ := step (q*c) le_rfl
  have u := (Nat.mul_le_mul_left q ((cap _ le_rfl b hb).trans size))
  rw [← Nat.mul_assoc] at u
  rw [Nat.add_mul] at v
  have := Nat.mul_pos qp (card_pos.mpr ne)
  omega
end CycleLengths.Shorten
