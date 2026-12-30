import CycleLengths.Separated

namespace CycleLengths.Segment
open SimpleGraph Finset Mesh
open scoped Pointwise
variable {V : Type*} {G : SimpleGraph V} {n a h b D u : ℕ} {P : Segment G n}
  {F K : Row} {I : Finset (Slice n)}

lemma Singles.sum (s : P.Singles I K h) (ha : a ∈ ∑ i ∈ I, P.localSet i) :
    a ∈ P.savings := by
  apply Saving.full
  exact join_savings s.sep (Nat.zero_le n) le_rfl
    (fun i _ => ⟨Nat.zero_le _,i.order,i.bound⟩) (fun _ _ _ e => mem_local e) ha

def singleError (I : Finset (Slice n)) (h b D : ℕ) :=
  #I*(h/b)+10*slack (b*D) h

structure Batch (P : Segment G n) (I : Finset (Slice n)) (K F : Row) (b D h : ℕ)
    (A : ℕ → ℕ) (a : ℕ) (f : Slice n → ℕ) (Z : Row) : Prop where
  reserve : P.Reserve F A (slack (b*D) h)
  cut : a ≤ A n
  localSave : ∀ i ∈ I, P.Saving i.lo i.hi (f i)
  order : a ≤ ∑ i ∈ I, f i
  record : Z ⊆ Ico a (∑ i ∈ I, f i) ∩ P.savings
  spaced : Separated Z
  count : (∑ i ∈ I, Slice.count K i) ≤
    6*Budget.num P.savings (Ico 0 a)+4*#Z+singleError I h b D
  sharp : (∑ i ∈ I, Slice.count K i) ≤
    5*Budget.num P.savings (Ico 0 a)+nu P.chords+4*#Z+singleError I h b D

lemma Singles.split (_s : P.Singles I K h) (bp : 0<b) :
    ∃ H ⊆ I, (∀ i ∈ H, 2<P.localGcd i) ∧
      ∃ L ⊆ I \ H, P.Light L K h b ∧
      (∑ i ∈ I, Slice.count K i) ≤ (∑ i ∈ H, Slice.count K i) +
      (∑ i ∈ L, Slice.count K i) + #I*(h/b) := by
  classical
  let H := I.filter (fun i => 2<P.localGcd i)
  let L := (I \ H).filter fun i => h ≤ b*Slice.count K i
  have sub : H ⊆ I := filter_subset _ _
  have v : L ⊆ I \ H := filter_subset _ _
  refine ⟨H,sub,fun i hi => (mem_filter.mp hi).2,L,v,?_,?_⟩
  · intro i hi
    obtain ⟨e,u⟩ := mem_filter.mp hi
    obtain ⟨p,q⟩ := mem_sdiff.mp e
    exact ⟨le_of_not_gt (fun t => q (mem_filter.mpr ⟨p,t⟩)),u⟩
  have l : ∑ i ∈ (I \ H) \ L, Slice.count K i ≤ #I*(h/b) := by
    apply (sum_le_card_nsmul _ _ (h/b) ?_).trans
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card (sdiff_subset.trans sdiff_subset))
    intro i hi
    obtain ⟨g,r⟩ := mem_sdiff.mp hi
    apply (Nat.le_div_iff_mul_le bp).mpr
    rw [Nat.mul_comm]
    exact le_of_not_ge (fun m => r (mem_filter.mpr ⟨g,m⟩))
  rw [← sum_sdiff sub,← sum_sdiff v]
  omega

lemma Singles.pairing (_s : P.Singles I K h) {H L : Finset (Slice n)}
    (sub : H ⊆ I) (v : L ⊆ I \ H) {f : Slice n → ℕ}
    (hf : ∀ i ∈ L, P.Saving i.lo i.hi (f i)) (eq : ∑ i ∈ L, f i=a)
    (val : u ∈ ∑ i ∈ H, P.localSet i) :
    ∃ g : Slice n → ℕ, (∀ i ∈ I, P.Saving i.lo i.hi (g i)) ∧ ∑ i ∈ I, g i=a+u := by
  obtain ⟨p,g,d⟩ := sum_iff.mp val
  let t := fun i => if i ∈ H then p i else if i ∈ L then f i else 0
  refine ⟨t,?_,?_⟩
  · intro i _
    unfold t
    split
    next h => exact mem_local (g i h)
    split
    next h => exact hf i h
    exact Saving.zero P i.order i.bound
  have off : ∀ i ∈ (I \ H) \ L, t i = 0 := by
    intro i hi
    obtain ⟨e,u⟩ := mem_sdiff.mp hi
    simp [t,u,(mem_sdiff.mp e).2]
  have hl : ∑ i ∈ L, t i=a := by
    rw [← eq]
    exact sum_congr rfl fun i hi => by simp [t,(mem_sdiff.mp (v hi)).2,hi]
  have hh : ∑ i ∈ H, t i=u := by
    rw [← d]
    exact sum_congr rfl fun i hi => by simp [t,hi]
  rw [← sum_sdiff sub,← sum_sdiff v,sum_eq_zero off,zero_add,hl,hh]

lemma glue (d : Ordered I Slice.lo Slice.hi) (f : Slice n → ℕ)
    (hf : ∀ i ∈ I, P.Saving i.lo i.hi (f i)) : (∑ i ∈ I, f i) ∈ P.savings := by
  apply Saving.full
  apply join_savings (U:=fun i => {f i}) d (Nat.zero_le n) le_rfl
    (fun i _ => ⟨Nat.zero_le _,i.order,i.bound⟩)
  · intro i hi a ha
    rw [mem_singleton.mp ha];exact hf i hi
  exact sum_iff.mpr ⟨f,fun _ _ => mem_singleton_self _,rfl⟩

theorem Singles.process (s : P.Singles I K h) (dis : Disjoint K F) (bp : 0<b) (dp : 0<D)
    (lin : ∀ i ∈ I, covered (P.cutPath i).chords ≤ D*#(P.localSet i)) :
    ∃ A a f Z, P.Batch I K F b D h A a f Z := by
  obtain ⟨H,sub,big,L,v,lt,loss⟩ := s.split bp
  have g : L ⊆ I := v.trans sdiff_subset
  obtain ⟨A,a,f,r,cut,_,hf,eq,c₁,c₂⟩ := (s.sub g).light lt bp dp
    (fun i hi => lin i (g hi)) dis
  have p := (s.sub sub).heavy big
  obtain ⟨t,ht,et⟩ := s.pairing sub v hf eq p.last
  obtain ⟨R,hR,le,sep,less⟩ := p.record
  refine ⟨A,a,t,Raise.slide a R,r,cut,ht,by rw [et];omega,?_,sep.slide a,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨q,qh,qt⟩ := s.pairing sub v hf eq (hR hi)
    have := less i hi
    exact mem_inter.mpr ⟨mem_Ico.mpr (by omega),qt ▸ glue s.sep q qh⟩
  · rw [Raise.slide_size,singleError]
    omega
  rw [Raise.slide_size,singleError]
  omega
end CycleLengths.Segment
