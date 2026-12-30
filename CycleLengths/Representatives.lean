import CycleLengths.EndPairs
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b : Tile} {o : Bool}

def bundleOf (F : Finset Tile) (g : BoxName) := F.filter fun i => i.1=g

structure Representatives (n : ℕ) (T : Row) (f : ℕ → ℕ) (F : Finset Tile)
    (L R : Tile → Row) (O : BoxName → Bool) (x y : Tile → ℕ) : Prop where
  left : ∀ i ∈ F, x i ∈ L i ∧ x i ≤ n
  right : ∀ i ∈ F, y i ∈ R i ∧ y i ≤ n
  link : ∀ i ∈ F, UsesArrow T f (x i) (y i)
  distinct : ∀ i ∈ F, ∀ j ∈ F, i.1=j.1 → x i=x j → i=j
  order : ∀ i ∈ F, ∀ j ∈ F, i.1=j.1 → x i<x j →
    Ahead (L i) (L j) ∧ sideOrder (O i.1) (R i) (R j)

lemma Raw.represent (v : Raw n w T f M Z C L R U V O) :
    ∃ x y, Representatives n T f (Z.image C) L R O x y := by
  choose! s hs eq using (fun i (hi : i ∈ Z.image C) => mem_image.mp hi)
  let x := fun i => lowSite T f (s i)
  let y := fun i => highSite T f (s i)
  have members (i) (hi : i ∈ Z.image C) : x i ∈ L i ∧ y i ∈ R i := by
    have z := v.occupied _ (hs i hi)
    rw [eq i hi] at z
    exact z
  refine ⟨x,y,?_,?_,?_,?_,?_⟩
  · exact fun i h => ⟨(members i h).1,Nat.le_of_lt_succ
      (mem_range.mp ((v.pairs i h).1.fit (members i h).1))⟩
  · exact fun i h => ⟨(members i h).2,Nat.le_of_lt_succ
      (mem_range.mp ((v.pairs i h).2.1.fit (members i h).2))⟩
  · exact fun i h => ⟨s i,v.sub (hs i h),site_edge T f (s i,false)⟩
  · intro i hi j hj e h
    by_contra ne
    have a := (members _ hi).1
    have b := (members _ hj).1
    rcases v.straight _ hi _ hj e ne with p|p
    · exact (p.1 _ a _ b).ne h
    exact (p.1 _ b _ a).ne h.symm
  intro i hi j hj e l
  have ne : i ≠ j := fun g => l.ne (congrArg x g)
  exact (v.straight _ hi _ hj e ne).resolve_right
    (fun p => not_lt_of_ge l.le (p.1 _ (members _ hj).1 _ (members _ hi).1))

lemma Representatives.inj (v : Representatives n T f F L R O x y) (g : BoxName) :
    Set.InjOn x ↑(bundleOf F g) := by
  intro a ha b hb
  obtain ⟨u,p⟩ := mem_filter.mp ha
  obtain ⟨s,q⟩ := mem_filter.mp hb
  exact v.distinct _ u _ s (p.trans q.symm)

lemma Representatives.yorder (v : Representatives n T f F L R O x y)
    (ha : a ∈ F) (hb : b ∈ F) (eq : a.1=b.1) (l : x a<x b) :
    earlier (O a.1) (y a) (y b) := by
  have k := (v.order _ ha _ hb eq l).2
  have i := (v.right _ ha).1
  have j := (v.right _ hb).1
  unfold sideOrder at k
  unfold earlier
  split at k <;> rename_i h
  · rw [if_pos h];exact k _ i _ j
  rw [if_neg h];exact k _ j _ i

def score (N : ℕ) (o : Bool) (u v : ℕ) := u + if o then v else N-1-v

lemma score_diff {a b c d N : ℕ} (p : a<b) (q : earlier o c d) (s : c<N) (t : d<N) :
    apart (score N o a c) (score N o b d)=apart a b+apart c d := by
  cases o <;> simp [score,earlier,apart] at * <;> omega

lemma Representatives.close {g : BoxName} (v : Representatives n T f F L R O x y)
    (ar : Arrows (n+1) T f) (s : A ⊆ bundleOf F g) (large : t < #A) (tp : 0<t) :
    ∃ i ∈ A, ∃ j ∈ A, x i < x j ∧
      apart (location T f (x i)) (location T f (x j)) +
      apart (location T f (y i)) (location T f (y j)) < unitWidth (4*(n+1)) t := by
  let N := 2*(n+1)
  let u := fun i => score N (O g) (location T f (x i)) (location T f (y i))
  have fit (i) (hi : i ∈ A) : location T f (x i)<N ∧ location T f (y i)<N := by
    have h := (mem_filter.mp (s hi)).1
    exact ⟨(loc_mono _ _ (Nat.lt_succ_of_le (v.left _ h).2)).trans_le ar.limit,
      (loc_mono _ _ (Nat.lt_succ_of_le (v.right _ h).2)).trans_le ar.limit⟩
  have bound (i) (hi : i ∈ A) : u i<4*(n+1) := by
    have := fit _ hi
    unfold u score
    unfold N at *
    split <;> omega
  have eq (i) (hi : i ∈ A) (j) (hj : j ∈ A) (l : x i<x j) :
      apart (u i) (u j)=apart (location T f (x i)) (location T f (x j))+
        apart (location T f (y i)) (location T f (y j)) := by
    obtain ⟨a,e⟩ := mem_filter.mp (s hi)
    obtain ⟨b,m⟩ := mem_filter.mp (s hj)
    have h := v.yorder a b (e.trans m.symm) l
    rw [e] at h
    exact score_diff (loc_mono _ _ l) (earlier_imp h (loc_mono _ _ ·) (loc_mono _ _ ·))
      (fit _ hi).2 (fit _ hj).2
  obtain ⟨i,hi,j,hj,ne,l⟩ := two_near bound large tp
  have diff : x i ≠ x j := fun z => ne (v.inj g (s hi) (s hj) z)
  rcases lt_or_gt_of_ne diff with p|p
  · exact ⟨i,hi,j,hj,p,(eq _ hi _ hj p).symm.trans_lt l⟩
  rw [show apart (u i) (u j)=apart (u j) (u i) by unfold apart;omega] at l
  exact ⟨j,hj,i,hi,p,(eq _ hj _ hi p).symm.trans_lt l⟩
end CycleLengths.Arrangement
