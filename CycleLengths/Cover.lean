import CycleLengths.Path

/-! Circular form of Lemma 3.1. Cut at an uncovered interior point if possible.
Otherwise take a minimal cover by interiors and cut at a private point. -/
namespace CycleLengths
open Finset
variable {ι : Type*} [DecidableEq ι]

def rot (n p x : ℕ) := (p+x)%n
def shift (n p s : ℕ) := (s+n-p)%n
lemma rot_inj {n p i j : ℕ} (hp : p < n) (hi : i < n) (hj : j < n)
    (h : rot n p i = rot n p j) : i=j := by
  have form (x : ℕ) (hx : x < n) : rot n p x = if p+x < n then p+x else p+x-n := by
    unfold rot
    split
    · exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [form _ hi,form _ hj] at h
  split_ifs at h <;> omega

lemma rot_shift {n p : ℕ} (hp : p < n) (s x : ℕ) :
    rot n p (shift n p s + x) = rot n s x := by
  unfold rot shift
  rw [← Nat.add_assoc,← Nat.mod_add_mod (p + _),Nat.add_mod_mod,Nat.mod_add_mod]
  rw [show p+(s+n-p)+x = s+x+n by omega,Nat.add_mod_right]

def cInt (n : ℕ) (s w : ι → ℕ) (i : ι) :=
  (Ioo 0 (2*w i+1)).image (rot n (s i))
def cVert (n : ℕ) (s w : ι → ℕ) (i : ι) :=
  (Icc 0 (2*w i+1)).image (rot n (s i))
def cEdge (n : ℕ) (s w : ι → ℕ) (i : ι) :=
  (range (2*w i+1)).image (rot n (s i))
def CPacks (n : ℕ) (s w : ι → ℕ) (A : Finset ι) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (cEdge n s w i) (cEdge n s w j)
def CFork (n : ℕ) (s w : ι → ℕ) (S : Finset ι) :=
  ∃ i ∈ S, ∃ j ∈ S, w i = 1 ∧ w j = 1 ∧ s j = rot n (s i) 2

variable {n p : ℕ} {s w : ι → ℕ} {S A : Finset ι}

omit [DecidableEq ι] in
lemma cut_bound (hp : p < n) {i : ι} (hi : p ∉ cInt n s w i) :
    shift n p (s i) + (2*w i+1) ≤ n := by
  have ht : shift n p (s i) < n := Nat.mod_lt _ (by omega)
  by_contra bad
  apply hi
  apply mem_image.mpr
  refine ⟨n-shift n p (s i),mem_Ioo.mpr ⟨by omega,by omega⟩,?_⟩
  rw [← rot_shift hp, Nat.add_sub_of_le ht.le,rot,Nat.add_mod_right,Nat.mod_eq_of_lt hp]

omit [DecidableEq ι] in
lemma cut_pack (hp : p < n) (hn : p ∉ S.biUnion (cInt n s w)) (ha : A ⊆ S)
    (h : Pack (fun i => shift n p (s i)) (fun i => shift n p (s i)+2*w i+1) A) :
    CPacks n s w A := by
  intro i hi j hj ne
  have cb (k : ι) (hk : k ∈ A) := cut_bound (s := s) (w := w) hp (i := k)
    (fun hm => hn (mem_biUnion.mpr ⟨k,ha hk,hm⟩))
  have bi := cb i hi
  have bj := cb j hj
  refine disjoint_left.mpr ?_
  intro z hzi hzj
  obtain ⟨a,ha',ea⟩ := mem_image.mp hzi
  obtain ⟨b,hb',eb⟩ := mem_image.mp hzj
  rw [mem_range] at ha' hb'
  rw [← rot_shift hp] at ea eb
  have eq := rot_inj hp (i := shift n p (s i)+a) (j := shift n p (s j)+b)
    (by omega) (by omega) (ea.trans eb.symm)
  have hh := h i hi j hj ne
  dsimp at hh
  omega

omit [DecidableEq ι] in
lemma cVert_bound (hp : p < n) (S : Finset ι) (s w : ι → ℕ) :
    #(S.biUnion (cVert n s w)) ≤ #(S.biUnion
      (closedArc (fun i => shift n p (s i)) (fun i => shift n p (s i)+2*w i+1))) := by
  apply le_trans _ (card_image_le (f := rot n p))
  apply card_le_card
  intro z hz
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  rw [mem_Icc] at ha
  exact mem_image.mpr ⟨shift n p (s i)+a,
    mem_biUnion.mpr ⟨i,hi,mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩⟩,rot_shift hp _ _⟩

omit [DecidableEq ι] in
lemma cInt_bound (hp : p < n) (S : Finset ι) (s w : ι → ℕ) :
    #(S.biUnion (cInt n s w)) ≤ #(S.biUnion
      (inside (fun i => shift n p (s i)) (fun i => shift n p (s i)+2*w i+1))) := by
  apply le_trans _ (card_image_le (f := rot n p))
  apply card_le_card
  intro z hz
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  rw [mem_Ioo] at ha
  exact mem_image.mpr ⟨shift n p (s i)+a,
    mem_biUnion.mpr ⟨i,hi,mem_Ioo.mpr ⟨by dsimp; omega,by dsimp; omega⟩⟩,rot_shift hp _ _⟩

lemma private_cut (f : ι → Finset ℕ) (hn : 0 < n) (h : range n ⊆ S.biUnion f) :
    ∃ T ⊆ S, ∃ i ∈ S, ∃ x < n, x ∉ T.biUnion f ∧ n ≤ #(f i) + #(T.biUnion f) := by
  classical
  let D := S.powerset.filter fun U => range n ⊆ U.biUnion f
  obtain ⟨U,hu,hmin⟩ := exists_min_image D card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨ss,cv⟩ := mem_filter.mp hu
  have su := mem_powerset.mp ss
  obtain ⟨i,hi,_⟩ := mem_biUnion.mp (cv (mem_range.mpr hn))
  have s := Subset.trans (erase_subset i U) su
  have bad : ¬ range n ⊆ (U.erase i).biUnion f := by
    intro e
    exact (not_le_of_gt (card_lt_card (erase_ssubset hi)))
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr s,e⟩))
  obtain ⟨x,hx,hno⟩ := not_subset.mp bad
  refine ⟨_,s,i,su hi,x,mem_range.mp hx,hno,?_⟩
  have a := card_le_card cv
  rw [card_range] at a
  have b : f i ∪ (U.erase i).biUnion f = U.biUnion f := by
    rw [← biUnion_insert,insert_erase hi]
  rw [← b] at a
  exact a.trans (card_union_le _ _)

theorem cycle_cover (n : ℕ) (S : Finset ι) (s w : ι → ℕ)
    (hn : 0 < n) (hs : ∀ i ∈ S, s i < n)
    (hw : ∀ i ∈ S, 5 * (2*w i+1) ≤ n) (hpos : ∀ i ∈ S, 0 < w i) :
    ∃ A ⊆ S, CPacks n s w A ∧ Award w A #(S.biUnion (cVert n s w)) (CFork n s w S) := by
  by_cases h : range n ⊆ S.biUnion (cInt n s w)
  · obtain ⟨T,st,i,hi,p,hp,hno,c⟩ := private_cut _ hn h
    let l := fun j => shift n p (s j)
    obtain ⟨A,sa,pa,b⟩ := interior_bound T l (fun j => l j + 2*w j+1) w (by intros; rfl)
    have low := (cInt_bound hp T s w).trans b
    have high : #(cInt n s w i) ≤ 2*w i := by
      apply card_image_le.trans
      rw [Nat.card_Ioo]; omega
    have m := hw i hi
    have size : #(S.biUnion (cVert n s w)) ≤ n := by
      apply le_trans _ (card_range n).le
      apply card_le_card
      intro x hx
      obtain ⟨j,_,hx⟩ := mem_biUnion.mp hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hn)
    have k : #(S.biUnion (cVert n s w)) ≤ 5 * ∑ j ∈ A, w j := by omega
    exact ⟨A,Subset.trans sa st,cut_pack hp hno sa pa,⟨by omega,fun e => (not_lt_of_ge k e).elim⟩⟩
  obtain ⟨p,hp',hno⟩ := not_subset.mp h
  have hp := mem_range.mp hp'
  let l := fun j => shift n p (s j)
  obtain ⟨A,sa,pa,b⟩ := path_cover S l (fun j => l j + 2*w j+1) w (by intros; rfl) hpos
  refine ⟨A,sa,cut_pack hp hno sa pa,b.shrink (cVert_bound hp S s w) ?_⟩
  rintro ⟨i,hi,j,hj,ui,uj,e⟩
  refine ⟨i,hi,j,hj,ui,uj,?_⟩
  change shift n p (s j) = shift n p (s i)+2 at e
  rw [← rot_shift hp (s i) 2, ← e, ← Nat.add_zero (shift n p (s j)),
      rot_shift hp,rot,Nat.add_zero,Nat.mod_eq_of_lt (hs j hj)]
end CycleLengths
