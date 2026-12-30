import CycleLengths.Combine
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh Raise
variable {n k m M D L e K t : ℕ} {C : Row} {E : ℕ → Row} {β : ℚ}
  {T Z : Finset Row}

def classes (M : ℕ) [NeZero M] (C : Row) (E : ℕ → Row) :=
  C.biUnion (fun i => univ.image (fun r : ZMod M => lane r (E i)))

lemma classes_count [NeZero M] (E : ℕ → Row) (sz : #C ≤ m) : #(classes M C E) ≤ m*M := by
  apply (card_biUnion_le_card_mul _ _ M ?_).trans (Nat.mul_le_mul_right _ sz)
  intro i _
  exact card_image_le.trans (by rw [card_univ,ZMod.card])

structure Outer (k m M D L e K t : ℕ) (β : ℚ) : Prop where
  u : Tuning k m M D L e K β
  pos : 0<t
  uniform : ∀ N : ℕ, t ≤ N → ∀ S : Finset Row, #S ≤ m*M →
    ∃ P G, Uniform P G S (range N) t (2*k) (refinement K L) k (β/M)

lemma outer (u : Tuning k m M D L e K β) : ∃ t, Outer k m M D L e K t β := by
  have p := Nat.mul_pos u.plan.ep u.plan.cfg.mp
  obtain ⟨t,h,v⟩ := Raise.uniform (2*k) (refinement K L) k (m*M) p
  have h' : β/M = 1/((e*M:ℕ):ℚ) := by
    rw [Nat.cast_mul,← div_div,(eq_div_iff (Nat.cast_pos.mpr u.plan.ep).ne').mpr u.plan.pe]
  rw [← h'] at v
  exact ⟨t,u,h,v⟩

lemma omitted (tile : Tiling T (range n)) (sub : Z ⊆ T) (sz : #C ≤ m)
    (bd : ∀ J ∈ T, #J ≤ n/k) (lost : k*(∑ J ∈ T \ Z, #J) ≤ n) :
    k*(∑ J ∈ T \ Z.filter (fun J => Disjoint J C), #J) ≤ (m+1)*n := by
  let G := Z.filter (fun J => Disjoint J C)
  have d : G ⊆ Z := filter_subset _ _
  have hits (J) (h : J ∈ Z \ G) : J ∈ T ∧ (J ∩ C).Nonempty := by
    obtain ⟨j,t⟩ := mem_sdiff.mp h
    exact ⟨sub j,nonempty_iff_ne_empty.mpr (fun e =>
      t (mem_filter.mpr ⟨j,disjoint_iff_inter_eq_empty.mpr e⟩))⟩
  have u := occupied_size tile bd C hits
  have a := Nat.mul_le_mul_left k (u.trans (Nat.mul_le_mul_right _ sz))
  rw [Nat.mul_left_comm] at a
  have v := a.trans (Nat.mul_le_mul_left m (Nat.mul_div_le n k))
  have eq : (∑ J ∈ T \ G, #J) = (∑ J ∈ T \ Z, #J) + ∑ J ∈ Z \ G, #J := by
    exact Nat.add_right_cancel (show (∑ J ∈ T \ G, #J) + (∑ J ∈ G, #J) = _ + (∑ J ∈ G, #J) by
      rw [sum_sdiff (d.trans sub), Nat.add_assoc, sum_sdiff d, sum_sdiff sub])
  change k*(∑ J ∈ T \ G, #J) ≤ _
  rw [eq,Nat.mul_add,Nat.add_mul,one_mul]
  omega

lemma Outer.divide (o : Outer k m M D L e K t β) (sz : #C ≤ m)
    (E : ℕ → Row) (large : t*(cutoff k m M L e K + 1) ≤ n) :
    ∃ T Z, Tiling T (range n) ∧ Z ⊆ T ∧ #Z ≤ t ∧
      (∀ J ∈ Z, cutoff k m M L e K ≤ #J) ∧ (∀ J ∈ Z, #J ≤ n/k) ∧
      (∀ J ∈ Z, ∀ i ∈ C, Clean M (refinement K L) β (E i) J) ∧
      (∀ J ∈ Z, Disjoint J C) ∧ k*(∑ J ∈ T \ Z, #J) ≤ (m+1)*n := by
  letI : NeZero M := ⟨o.u.plan.cfg.mp.ne'⟩
  have a : t ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans large
  obtain ⟨T,Z,u⟩ := o.uniform n a (classes M C E) (classes_count E sz)
  have p := o.u.kp
  have bd (J) (h : J ∈ T) : #J ≤ n/k := by
    have v := (u.sizes J h).2
    rw [card_range,Nat.mul_assoc] at v
    apply (Nat.le_div_iff_mul_le (by omega : 0<k)).mpr
    rw [Nat.mul_comm]
    omega
  let Y := Z.filter (fun J => Disjoint J C)
  have yz : Y ⊆ Z := filter_subset _ _
  have yt := yz.trans u.sub
  refine ⟨T,Y,u.tile,yt,(card_le_card yt).trans u.small,?_,fun J h => bd J (yt h),
    ?_,fun J h => (mem_filter.mp h).2,omitted u.tile u.sub sz bd (by simpa using u.lost)⟩
  · intro J h
    have g := (u.sizes J (yt h)).1
    rw [card_range] at g
    exact (Nat.le_succ _).trans (Nat.le_of_mul_le_mul_left (large.trans g) o.pos)
  intro J h i hi r
  exact u.flat J (yz h) _ (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_univ r)⟩)
end CycleLengths.Segment
