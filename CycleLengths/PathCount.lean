import CycleLengths.CountFinite
namespace CycleLengths.Segment
universe u
open Finset Mesh SimpleGraph Paired
variable {n h l j g b d t D c : ℕ}

def overhead (b D t : ℕ) :=
  10*slack (b*D) 1+Paired.charge b coeff 1+t*(16+2)+2*(t*(slack (b*D) 1+1))

lemma overhead_bound (hp : 1 ≤ h) (b D t g : ℕ) :
    10*slack (b*D) h+g*Paired.charge b coeff h+t*(16+2*h)+2*(t*(slack (b*D) h+1)) ≤
    (g+1)*h*overhead b D t := by
  let v := (g+1)*h
  have l : h ≤ v := Nat.le_mul_of_pos_left h (Nat.succ_pos _)
  have a : slack (b*D) h+1 ≤ v*(slack (b*D) 1+1) := by
    apply le_trans _ (Nat.mul_le_mul_right _ l)
    unfold slack EvenSums.waste
    linarith
  have u : g*Paired.charge b coeff h ≤ v*Paired.charge b coeff 1 := by
    unfold Paired.charge v
    rw [Nat.mul_one,Nat.mul_comm _ h,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  change _ ≤ v*overhead b D t
  unfold overhead
  have w : slack (b*D) h ≤ v*slack (b*D) 1 := by
    apply le_trans _ (Nat.mul_le_mul_right _ l)
    unfold slack EvenSums.waste;linarith
  linarith [Nat.mul_le_mul_left t a,Nat.mul_le_mul_left t (show 16+2*h ≤ v*(16+2) by omega)]

lemma count_error (dp : 0<d) (bp : b=8*d*(c+1)) (hp : 1 ≤ h)
    (high : (4*(b*coeff)+1)*b ≤ h) (few : (j+l)*h ≤ c*(n+1))
    (rare : 8*d*overhead b D t*((g+1)*h) ≤ n+1) :
    countError n h j l g b D t (8*d) ≤ (n+1)/d := by
  have pos : 0<b := bp.symm ▸ Nat.mul_pos (by omega) (by omega)
  have z := (Nat.le_div_iff_mul_le pos).mpr high
  have all : (j+l)*(h/b) ≤ (n+1)/(8*d) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<8*d)).mpr
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos c)
    calc
      _ = (j+l)*(b*(h/b)) := by rw [bp,Nat.succ_eq_add_one];ring
      _ ≤ (j+l)*h := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ _ := few.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have u := (overhead_bound hp b D t g).trans (show (g+1)*h*overhead b D t ≤ (n+1)/(8*d) by
    apply (Nat.le_div_iff_mul_le (by omega : 0<8*d)).mpr
    rw [Nat.mul_comm,← Nat.mul_assoc,Nat.mul_right_comm]
    exact rare)
  have q : 8*((n+1)/(8*d)) ≤ (n+1)/d := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    rw [Nat.mul_right_comm];exact Nat.mul_div_le _ _
  unfold countError pairError tax
  have smaller := (Nat.mul_le_mul_left l z).trans ((Nat.mul_le_mul_right _ (Nat.le_add_left l j)).trans all)
  have nd : 0 ≤ (n+1)/(8*d) := Nat.zero_le _
  linarith

def suitable (c T N n h j l g : ℕ) :=
  N ≤ n+1 ∧ T ≤ h ∧ (j+l)*h ≤ c*(n+1) ∧ T*((g+1)*h) ≤ n+1

/-- Path counting with error at most (n+1)/d. The threshold T and the minimum
order N depend only on the error, the bound m for marked centres and c in the
bound c(n+1)/h on the number of pieces. Positions in U and H are read from the right. -/
theorem lemma3_2 (m c d : ℕ) (dp : 0<d) :
    ∃ T N : ℕ, 0<T ∧ ∀ n h j l g : ℕ, suitable c T N n h j l g →
    ∀ {V : Type u} {G : SimpleGraph V} (P : Segment G n) (K C U : Row) (E H : ℕ → Row),
    P.Partition K h j l g → P.Earlier C E → P.flip.Earlier U H →
    #C ≤ m → #U ≤ m → Disjoint K (C.biUnion E) → Disjoint (reflect n K) (U.biUnion H) →
    #K+2*max #(C.biUnion E) #(U.biUnion H) ≤ 6*#P.savings+(n+1)/d ∧
    #K ≤ 5*#P.savings+nu P.chords+(n+1)/d := by
  obtain ⟨D,t,N,_,rule⟩ := count_finite.{u} m (8*d) (by omega)
  let b := 8*d*(c+1)
  let T := (4*(b*coeff)+1)*b+8*d*overhead b D t+1
  refine ⟨T,N,Nat.succ_pos _,?_⟩
  intro n h j l g ok V G P K C U E H q r v s z a f
  obtain ⟨size,high,few,rare⟩ := ok
  have hp : 0<h := (Nat.succ_pos _).trans_le high
  have bp : 0<b := Nat.mul_pos (by omega) (Nat.succ_pos _)
  obtain ⟨x,y⟩ := rule _ _ _ _ _ _ size bp hp P K C U E H q r v s z a f
  have w := count_error (b:=b) (D:=D) (t:=t) dp rfl hp (by unfold T at high;omega) few
    ((Nat.mul_le_mul_right _ (show 8*d*overhead b D t ≤ T by unfold T;omega)).trans rare)
  exact ⟨x.trans (Nat.add_le_add_left w _),y.trans (Nat.add_le_add_left w _)⟩
end CycleLengths.Segment
