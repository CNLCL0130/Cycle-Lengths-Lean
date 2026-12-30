import CycleLengths.Bank
import CycleLengths.Early
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh Raise
variable {V : Type*} {G : SimpleGraph V} {n j y q B x l N k m M D L e K h : ℕ}
  {P : Segment G n} {I F J : Row} {A : ℕ → ℕ} {E : ℕ → Row} {β : ℚ}

def band (n q B x y : ℕ) (A : ℕ → ℕ) :=
  Ico (startPos n q y A+ (3*B+2)) (startPos n q x A)

def debit (A : ℕ → ℕ) (h B l N : ℕ) :=
  min (A (l+N)) (2*h+B) - min (A l) (2*h+B)

lemma Reserve.debit (r : P.Reserve F A B) (le : l ≤ y) (up : y ≤ l+N) (yn : y ≤ n)
    (nh : N ≤ h) (low : A l<N) : A y ≤ A l+Segment.debit A h B l N := by
  have := r.growth le yn
  have := r.mono up
  unfold Segment.debit
  omega

lemma high_charge {f g t d : ℕ} (p : 0<k) (eq : t=inset N k)
    (l : f ≤ g+7*B+2*t+(3*B+2)) :
    k*f ≤ k*g+(m+3)*N+k*(10*B+4+d) := by
  have h := Nat.mul_le_mul_left k l
  have v := (inset_spec p N).2
  rw [← eq] at v
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_left_comm k _ t,Nat.mul_left_comm k _ B] at h ⊢
  omega

lemma low_charge {f g u d : ℕ}
    (l : k*f ≤ k*u+(m+3)*N+2*k) (cost : u ≤ g+(d+B+3*B+2)) :
    k*f ≤ k*g+(m+3)*N+k*(10*B+4+d) := by
  have v := Nat.mul_le_mul_left k cost
  simp only [Nat.mul_add,Nat.mul_left_comm k _ B] at v ⊢
  omega

theorem MarkedCell.band (c : P.MarkedCell k m M D L e K β l N J I E)
    (s : P.Suffix I y j q) (qn : q+(l+N) ≤ n)
    (hx : x=l+inset N k) (hy : y=l+N-inset N k) (nh : N ≤ h)
    (r : P.Reserve F A B) (cnt : leafCount J I E ≤ #(J ∩ F)) :
    ∃ U, Budget.Family U (Segment.band n q B x y A) ∧ #U ≤ K ∧
      k*leafCount J I E ≤ k*Budget.total P.savings U+(m+3)*N+
        k*(10*B+4+debit A h B l N) := by
  have w := (c.param.width c.big).2.2.2
  have kp := c.param.kp
  have pk := c.param.plan.kp
  by_cases high : N ≤ A l
  · obtain ⟨p,hp,he⟩ := c.hit s.mem (le_refl l) (by omega)
    rw [mem_Ico] at hp
    have := r.mono hp.1
    have b := r.early (x:=x) s (c.edge _ s.mem p he) (by omega) (by omega) (by omega) (by omega)
    have cm := middle_mass F l N (inset N k)
    rw [← c.cell,← hx,← hy] at cm
    let R := Ico (startPos n q y A) (startPos n q x A)
    obtain ⟨U,f,z,v⟩ := Budget.restrict_family P.savings
      (Budget.singleton (H:=R) ⟨_,_,rfl⟩) (Segment.band n q B x y A) ⟨_,_,rfl⟩
    rw [card_singleton] at z
    have cost : #(R \ Segment.band n q B x y A) ≤ 3*B+2 := Budget.crop.trans (by omega)
    rw [Budget.total,sum_singleton] at v
    refine ⟨U,f,z.trans pk,high_charge (by omega) (t:=inset N k) rfl ?_⟩
    unfold R at v cost
    omega
  obtain ⟨a,pre,aa,ab⟩ := r.near 0 l (by omega) (by omega)
  rw [r.zero,zero_add] at aa ab
  let o := n+a-y-q
  have orig : o+y+q=n+a := by unfold o;omega
  obtain ⟨T,t,z,v⟩ := c.savings s hy pre orig
  obtain ⟨U,f,sz,cost⟩ := Budget.restrict_family P.savings t (Segment.band n q B x y A) ⟨_,_,rfl⟩
  have d := r.debit (y:=y) (l:=l) (N:=N) (by omega) (by omega) (by omega) nh (by omega)
  have g := r.mono (by omega : l ≤ x)
  have cut : #(Ico o (o+(N-2*inset N k)) \ Segment.band n q B x y A) ≤
      debit A h B l N+B+3*B+2 := by
    apply Budget.crop.trans
    unfold startPos
    omega
  exact ⟨U,f,sz.trans z,low_charge v (cost.trans (Nat.add_le_add_left cut _))⟩
end CycleLengths.Segment
