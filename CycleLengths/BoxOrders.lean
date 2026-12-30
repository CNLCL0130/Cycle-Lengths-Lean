import CycleLengths.DirectedCells
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι κ : Type*} {S A : Finset ι} {X Y : ι → ℕ} {C D F : Row}
  {s b n w : ℕ} {K : ι → κ}

lemma Finer.lt (f : Finer n C D) {x y : ℕ} (a : x<n) (g : y<n) (h : level C x<level C y) :
    level D x<level D y := by
  apply lt_of_le_of_ne _ (fun e => h.ne (f _ a _ g e))
  exact level_mono _ (le_of_not_gt fun lt => not_le.mpr h (level_mono _ lt.le))

lemma close_of_tile (h : Narrow n C w) (v : w+b ≤ s+1) {x y : ℕ} (a : x<n) (p : y<n)
    (e : level C x=level C y) : close s b x y := by
  have := h _ a _ p e
  have := h _ p _ a e.symm
  unfold close;omega

lemma assign_orientation (S : Finset ι) (K : ι → κ) (o : ι → Bool)
    (f : ∀ i ∈ S, ∀ j ∈ S, K i=K j → o i=o j) :
    ∃ g : κ → Bool, ∀ i ∈ S, g (K i)=o i := by
  classical
  exact ⟨fun k => decide (∃ i ∈ S, K i=k ∧ o i=true),by
    intro i hi
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    refine ⟨?_,fun e => ⟨i,hi,rfl,e⟩⟩
    rintro ⟨j,hj,m,v⟩
    exact (f _ hi _ hj m.symm).trans v⟩

lemma boxed (m : Matching S X Y n) (f : Finer n C D) (h : Narrow n D w)
    (v : w+b ≤ s+1) (r : ι → ℕ)
    (cmp : ∀ i ∈ S, ∀ j ∈ S, targets X Y (level C) i=targets X Y (level C) j →
      close s b (X i) (X j) → close s b (Y i) (Y j) →
      r i=r j ∧ (X i+b ≤ X j → ¬zig b (r i) (Y i) (Y j))) :
    ∃ O, InBoxes S (targets X Y (level D)) X Y O b := by
  let g := targets X Y (level D)
  have step (i) (hi : i ∈ S) (j) (hj : j ∈ S) (e : g i=g j) :
      r i=r j ∧ (X i+b ≤ X j → ¬zig b (r i) (Y i) (Y j)) := by
    obtain ⟨a,c⟩ := m.fit i hi
    obtain ⟨l,p⟩ := m.fit j hj
    have x := congrArg Prod.fst e
    have y := congrArg Prod.snd e
    exact cmp _ hi _ hj (Prod.ext (f _ a _ l x) (f _ c _ p y))
      (close_of_tile h v a l x) (close_of_tile h v c p y)
  obtain ⟨O,gO⟩ := assign_orientation S g (fun i => decide (r i%2≠0)) (by
    intro i hi j hj e;dsimp only;rw [(step i hi j hj e).1])
  refine ⟨O,?_⟩
  intro i hi
  change Across (cluster S g i) X Y (O (g i)) b
  rw [gO i hi]
  apply Across.of_zig
  intro j hj k hk l
  obtain ⟨p,a⟩ := mem_filter.mp hj
  obtain ⟨q,e⟩ := mem_filter.mp hk
  rw [← (step _ p _ hi a).1]
  exact (step _ p _ q (a.trans e.symm)).2 l

lemma target_count (S : Finset ι) (X Y : ι → ℕ) (D : Row) :
    #(S.image (targets X Y (level D))) ≤ (#D+1)^2 := by
  let U := range (#D+1)
  have s : S.image (targets X Y (level D)) ⊆ U ×ˢ U := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (level_le _ _)),
      mem_range.mpr (Nat.lt_succ_of_le (level_le _ _))⟩
  simpa only [U,card_product,card_range,pow_two] using card_le_card s

abbrev BoxName := (ℕ × ℕ) × ℕ × ℕ
def boxNames (X Y : ι → ℕ) (C D : Row) := square (targets X Y (level C)) X Y D
def boxLimit (C D : Row) := (#C+1)^2*(#D+1)^2
def cutLoss (C D F : Row) (b r : ℕ) := ((#C+1)^2*(3*#D)+3*#F)*(2*(b+r)+1)

structure Sorted (S : Finset ι) (X Y : ι → ℕ) (B : ι → BoxName) (F : Row)
    (g r : ℕ) : Prop where
  groups : #(S.image B) ≤ g
  pairs : #(S.image (square B X Y F)) ≤ 2*#F+#(S.image B)
  outside : ApartBoxes S B X Y r
  inside : ∃ O, Separated S B X Y O F r

lemma pack_order [DecidableEq ι] (m : Matching S X Y n) (f : Finer n C D) (h : Narrow n D w)
    (long : ∀ i ∈ S, level C (X i)<level C (Y i))
    (no : ∀ i j, Pivot S X Y C D i j → endCell X Y C i=endCell X Y C j)
    (order : ∃ O, InBoxes S (targets X Y (level C)) X Y O b) (F : Row) (r : ℕ) :
    ∃ T ⊆ S, #(S \ T) ≤ cellCost C w+cutLoss C D F b r ∧
      Sorted T X Y (boxNames X Y C D) F (boxLimit C D) r := by
  obtain ⟨A,s,c,d⟩ := make_dedicated m f h long no
  obtain ⟨O,a⟩ := order
  obtain ⟨T,t,l,g,p,e,_,z⟩ := two_meshes (m.sub s) d (a.sub s) F r
  have sub := Subset.trans t s
  have y := target_count A X Y C
  refine ⟨T,sub,?_,g.trans (Nat.mul_le_mul_right _ y),p,e,_,z⟩
  have pay := l.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ y) _))
  have := card_sdiff_add_card_eq_card s
  have := card_sdiff_add_card_eq_card t
  have := card_sdiff_add_card_eq_card sub
  unfold cutLoss
  omega
end CycleLengths.Shorten
