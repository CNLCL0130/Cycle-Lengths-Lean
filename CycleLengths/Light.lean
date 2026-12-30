import CycleLengths.Initial

namespace CycleLengths.Segment
open SimpleGraph Finset Mesh EvenSums Dense
open scoped Pointwise
variable {V : Type*} {G : SimpleGraph V} {n a D h b : ℕ} {P : Segment G n}
  {I W : Finset (Slice n)} {K F : Row}

structure Singles (P : Segment G n) (I : Finset (Slice n)) (K : Row) (h : ℕ) : Prop where
  sep : Ordered I Slice.lo Slice.hi
  size : ∀ i ∈ I, i.size ≤ h
  count : ∀ i ∈ I, Slice.count K i ≤ covered (P.cutPath i).chords

def Light (P : Segment G n) (I : Finset (Slice n)) (K : Row) (h b : ℕ) :=
  ∀ i ∈ I, P.localGcd i ≤ 2 ∧ h ≤ b*Slice.count K i

lemma Singles.sub (s : P.Singles I K h) (e : W ⊆ I) : P.Singles W K h :=
  ⟨s.sep.sub e,fun _ hi => s.size _ (e hi),fun _ hi => s.count _ (e hi)⟩

lemma Singles.pos (s : P.Singles I K h) (v : P.Light I K h b) {i} (hi : i ∈ I) :
    0<Slice.count K i := Nat.pos_of_mul_pos_left ((Nat.succ_pos _).trans_le
      ((s.size i hi).trans (v i hi).2))

lemma Singles.chain (s : P.Singles I K h) (v : P.Light I K h b)
    (bp : 0<b) (dp : 0<D) (lin : ∀ i ∈ I, covered (P.cutPath i).chords ≤ D*#(P.localSet i))
    (dis : Disjoint K F) :
    P.Chain I Slice.lo Slice.hi (P.weight K) P.localSet (b*D) h F := by
  have lt (i) (hi : i ∈ I) : i.lo < i.hi := by
    have u := quarter (P:=P.cutPath i) (S:=(P.cutPath i).chords) (fun _ hm => valid _ hm)
    change _ ≤ 4*Dense.top (P.localSet i) at u
    have := (s.pos v hi).trans_le (s.count i hi)
    have := local_bound P i
    omega
  refine ⟨s.sep,fun i hi => ⟨lt i hi,i.bound,(Nat.le_succ _).trans (s.size i hi)⟩,
    fun i _ => weight_bound _ _ _,?_,fun _ _ _ e => mem_local e,
    ⟨Nat.mul_pos bp dp,?_,fun _ _ => min_le_right _ _⟩⟩
  · intro i _
    exact (Nat.add_le_add_right (min_le_left _ _) _).trans (i.room dis)
  intro i hi
  obtain ⟨l,h'⟩ := v i hi
  have p := (lemma3_4 (P.cutPath i) ((s.pos v hi).trans_le (s.count i hi))).1
  change 0<P.localGcd i at p
  have count : h ≤ b*D*#(P.localSet i) := by
    rw [Nat.mul_assoc]
    exact h'.trans (Nat.mul_le_mul_left _ ((s.count _ hi).trans (lin i hi)))
  have up := (local_bound P i).trans ((Nat.le_succ _).trans (s.size i hi))
  have z : 0 ∈ P.localSet i := (P.cutPath i).zero
  rcases (show P.localGcd i=1 ∨ P.localGcd i=2 by omega) with a|a
  · exact Or.inl ⟨z,a,count,up⟩
  exact Or.inr ⟨z,a,count,up⟩

lemma Singles.coeff (s : P.Singles I K h) (v : P.Light I K h b) :
    2*(∑ i ∈ I, Slice.count K i) ≤ 6*doubleWeight I P.localSet (P.weight K) ∧
    2*(∑ i ∈ I, Slice.count K i) ≤ 5*doubleWeight I P.localSet (P.weight K)+2*nu P.chords := by
  rw [doubleWeight_eq,mul_sum,mul_sum,mul_sum]
  refine ⟨sum_le_sum (fun i hi => (local_coeff (s.pos v hi) (s.count i hi) (v i hi).1).1),?_⟩
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (nu_sum P s.sep)) _)
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum (fun i hi => (local_coeff (s.pos v hi) (s.count i hi) (v i hi).1).2)

theorem Singles.light (s : P.Singles I K h) (v : P.Light I K h b)
    (bp : 0<b) (dp : 0<D) (lin : ∀ i ∈ I, covered (P.cutPath i).chords ≤ D*#(P.localSet i))
    (dis : Disjoint K F) :
    ∃ (A : ℕ → ℕ) (a : ℕ) (f : Slice n → ℕ),
      P.Reserve F A (slack (b*D) h) ∧ a ≤ A n ∧ A n ≤ a+waste (b*D) h ∧
      (∀ i ∈ I, P.Saving i.lo i.hi (f i)) ∧ (∑ i ∈ I, f i) = a ∧
      (∑ i ∈ I, Slice.count K i) ≤ 6*Budget.num P.savings (Ico 0 a)+10*slack (b*D) h ∧
      (∑ i ∈ I, Slice.count K i) ≤ 5*Budget.num P.savings (Ico 0 a)+nu P.chords+10*slack (b*D) h := by
  have c := s.chain v bp dp lin dis
  obtain ⟨a,ha,u,t,z⟩ := c.initial
  obtain ⟨f,hf,e⟩ := sum_iff.mp ha
  obtain ⟨p,q⟩ := s.coeff v
  refine ⟨_,a,f,c.reserve,by rwa [c.complete],by rwa [c.complete],fun _ hi => mem_local (hf _ hi),e,?_⟩
  unfold slack
  omega
end CycleLengths.Segment
