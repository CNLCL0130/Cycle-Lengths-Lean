import CycleLengths.Sliding
namespace CycleLengths.Paired
open Finset Mesh
open scoped Pointwise
variable {ι : Type*} [LinearOrder ι] {I : Finset ι} {J T : ι → Row}
  {a w k : ι → ℕ} {b h s L c t m e n p q : ℕ} {S : Row} {F : Finset Row}

def charge (b c h : ℕ) := (b*c*quota (b*c)+2)*h

def Account (S : Row) (s t h m e : ℕ) := ∃ F, Budget.Family F (Ico s t) ∧
  (∀ H ∈ F, #H ≤ h) ∧ m ≤ (∑ H ∈ F, pay S H)+e

lemma Account.zero (S : Row) (s t h e : ℕ) : Account S s t h 0 e :=
  ⟨∅,Budget.Family.empty _,by simp⟩

lemma Account.mono (r : Account S s t h m e) (l : p ≤ s) (u : t ≤ q) :
    Account S p q h m e := by
  obtain ⟨F,f,g,k⟩ := r
  exact ⟨F,f.mono (Ico_subset_Ico l u),g,k⟩

lemma Account.add (r : Account S s t h m e) (v : Account S t p h n q) (l : s ≤ t) (u : t ≤ p) :
    Account S s p h (m+n) (e+q) := by
  obtain ⟨F,f,g,k⟩ := r
  obtain ⟨G,d,y,z⟩ := v
  have sep : Disjoint (Ico s t) (Ico t p) := disjoint_left.mpr fun _ hi hj =>
    not_le.mpr (mem_Ico.mp hi).2 (mem_Ico.mp hj).1
  refine ⟨F ∪ G,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro A hA
    rcases mem_union.mp hA with a|a
    · exact (f.sub _ a).trans (Ico_subset_Ico le_rfl u)
    exact (d.sub _ a).trans (Ico_subset_Ico l le_rfl)
  · intro A ha B hb ne
    rcases mem_union.mp ha with a|a <;> rcases mem_union.mp hb with b|b
    · exact f.dis a b ne
    · exact sep.mono (f.sub _ a) (d.sub _ b)
    · exact sep.symm.mono (d.sub _ a) (f.sub _ b)
    exact d.dis a b ne
  · exact fun A hA => (mem_union.mp hA).elim (f.int A) (d.int A)
  · exact fun A hA => (mem_union.mp hA).elim (f.ne A) (d.ne A)
  · exact fun A hA => (mem_union.mp hA).elim (g A) (y A)
  rw [sum_union (f.sep d sep)];omega

lemma discard (f : Budget.Family F (Ico s L)) (sm : ∀ H ∈ F, #H ≤ h)
    (le : L ≤ t+h) (count : m ≤ (∑ H ∈ F, pay S H)+e) :
    Account S s t h m (e+2*h) := by
  let A := F.filter (fun H => H ⊆ Ico s t)
  have sub : A ⊆ F := filter_subset _ _
  have fit : (F \ A).biUnion id ⊆ Ico (t-h) L := by
    intro x hx
    obtain ⟨H,hH,mem⟩ := mem_biUnion.mp hx
    obtain ⟨g,out⟩ := mem_sdiff.mp hH
    have ex : ¬H ⊆ Ico s t := fun a => out (mem_filter.mpr ⟨g,a⟩)
    obtain ⟨y,hy,ny⟩ := not_subset.mp ex
    have := mem_Ico.mp (f.sub _ g hy)
    have := mem_Ico.mp (f.sub _ g mem)
    have z := sm _ g
    obtain ⟨p,q,rfl⟩ := f.int _ g
    rw [Nat.card_Ico] at z
    rw [mem_Ico] at ny
    have := mem_Ico.mp hy
    have := mem_Ico.mp mem
    exact mem_Ico.mpr (by omega)
  have dis : (↑(F \ A):Set Row).PairwiseDisjoint id :=
    fun _ a _ b => f.dis (sdiff_subset a) (sdiff_subset b)
  have loss : ∑ H ∈ F \ A, pay S H ≤ 2*h := by
    have a := card_le_card fit
    rw [card_biUnion dis,Nat.card_Ico] at a
    exact (sum_le_sum (s:=F \ A) (f:=pay S) (g:=fun i => #(id i))
      (fun _ _ => min_le_left _ _)).trans (a.trans (by omega))
  rw [← sum_sdiff sub] at count
  exact ⟨A,⟨fun _ a => (mem_filter.mp a).2,fun _ a _ b => f.dis (sub a) (sub b),
    fun _ a => f.int _ (sub a),fun _ a => f.ne _ (sub a)⟩,fun _ a => sm _ (sub a),by
      exact count.trans ((Nat.add_le_add_right (Nat.add_le_add_right loss _) _).trans (le_of_eq (by ac_rfl)))⟩

theorem Run.account (r : Run I s L c h a w k T J S) (bp : 0<b) (cp : 0<c)
    (hp : 0<h) (le : L ≤ t+h) :
    Account S s t h (∑ i ∈ I, k i) (#I*tax b c h+charge b c h) := by
  obtain ⟨E,f,u⟩ := choose (Nat.mul_pos bp cp) (fun i hi => (r.spec i hi).zero) h
  let V := fun i => slot (shift I w f i) (a i)
  obtain ⟨fam,short,inj⟩ := r.slots u
  have good (i) (hi : i ∈ I \ E) : k i ≤ pay S (V i)+tax b c h := by
    have m := (mem_sdiff.mp hi).1
    have z := (r.fit _ m).1
    apply (r.spec _ m).payment bp hp (Nat.le_of_succ_le (r.cap _ m))
      ((Nat.le_add_left _ _).trans (z.trans (Nat.le_add_right _ _)))
      (I:=prev I i) (f:=f) (J:=J) (fun j hj => u.ok _ (mem_filter.mp hj).1) (u.flex _ hi)
    intro x hx y hy v p
    change w i+(∑ j ∈ prev I i, f j)-v ∈ S
    rw [show w i+(∑ j ∈ prev I i, f j)-v=w i+y-x by omega]
    exact r.reach i m x hx y hy
  have left : ∑ i ∈ E, k i ≤ b*c*quota (b*c)*h := by
    apply (sum_le_card_nsmul E k h ?_).trans
    · rw [smul_eq_mul];exact Nat.mul_le_mul_right _ u.card
    exact fun i hi => (r.spec i (u.sub hi)).small.trans (r.cap _ (u.sub hi))
  rw [charge,Nat.add_mul,← Nat.add_assoc]
  apply discard fam short le
  have bound := sum_le_sum good
  rw [sum_add_distrib,sum_const,smul_eq_mul] at bound
  have v := Nat.mul_le_mul_right (tax b c h) (show #(I \ E) ≤ #I from card_le_card sdiff_subset)
  rw [sum_image inj,← sum_sdiff u.sub (f:=k)]
  unfold V at bound;omega
end CycleLengths.Paired
