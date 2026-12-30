import CycleLengths.Crop
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
open scoped Pointwise
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {C : Tracks G a b}
  {S T : Row} {f : ℕ → ℕ} {m L p : ℕ}

lemma zero_allows : C.Allows S f {0} := by
  refine ⟨mem_singleton_self _,?_⟩
  intro x hx
  rw [mem_singleton.mp hx]
  exact sweep_zero

lemma Allows.union {A B : Finset ℤ} (h : C.Allows S f A) (g : C.Allows S f B) :
    C.Allows S f (A ∪ B) :=
  ⟨mem_union_left _ h.1,fun x hx => (mem_union.mp hx).elim (h.2 x) (g.2 x)⟩

lemma gains {K : Row} (d : ℤ) (h : ∀ k ∈ K, 0 < d - (k:ℤ) ∧ C.Sweep S f (d-k)) :
    ∃ J, C.Allows S f J ∧ #K ≤ #J - 1 := by
  let A := K.image (fun k : ℕ => d-(k:ℤ))
  have e : #A = #K := card_image_of_injOn (by intro x _ y _ eq;dsimp at eq;omega)
  have pos (t : ℤ) (ht : t ∈ A) : 0 < t ∧ C.Sweep S f t := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    exact h k hk
  have out : (0:ℤ) ∉ A := fun g => (lt_irrefl 0) (pos 0 g).1
  refine ⟨insert 0 A,⟨mem_insert_self _ _,?_⟩,by rw [card_insert_of_not_mem out,e];omega⟩
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact sweep_zero
  exact (pos z hz).2

lemma left_count (ih : InductiveBound.{u} m L) (sz : #T < m) (h : C.Fits S f)
    (hp : p ∈ S) (sub : T ⊆ S) (low : ∀ x ∈ T, p+2 ≤ x ∧ f x < f p) :
    ∃ J, C.Allows S f J ∧ #T ≤ L*(#J-1) := by
  rcases T.eq_empty_or_nonempty with rfl|pos
  · exact ⟨_,zero_allows,by simp⟩
  obtain ⟨i,hi,j,hj,r,hr,s,hs,d⟩ := extremes pos f
  have ir : i ≤ r := Nat.le_of_lt_succ (d _ hi).2.1
  have js : f j ≤ f s := Nat.le_of_lt_succ (d _ hj).2.2.2
  obtain ⟨K,le,g⟩ := box_count ih sz (h.sub sub) ir (h _ (sub hr)).1 js
    (h _ (sub hs)).2.1 true false d
  have e (k) (hk : k ∈ K) : C.RL i r (f j) (f s) k := by
    simpa [coord,RL] using g k hk
  suffices ∃ J, C.Allows S f J ∧ #K ≤ #J-1 by
    obtain ⟨J,w,v⟩ := this
    exact ⟨J,w,le.trans (Nat.mul_le_mul_left _ v)⟩
  apply gains ((r:ℤ)-p+f p-f j-1)
  intro k hk
  have u := (low _ hi).1
  have v := (low _ hs).2
  have w := e k hk
  unfold RL at w
  have := w.bound ir js
  exact ⟨by omega,cut_left h hp (fun _ _ _ _ l =>
    ⟨(l _ (sub hr)).2.1,(l _ (sub hj)).2.2.1⟩) (by omega) ir js v w⟩

lemma right_count (ih : InductiveBound.{u} m L) (sz : #T < m) (h : C.Fits S f)
    (hp : p ∈ S) (sub : T ⊆ S) (high : ∀ x ∈ T, x+2 ≤ p ∧ f p < f x) :
    ∃ J, C.Allows S f J ∧ #T ≤ L*(#J-1) := by
  rcases T.eq_empty_or_nonempty with rfl|pos
  · exact ⟨_,zero_allows,by simp⟩
  obtain ⟨i,hi,j,hj,r,hr,s,hs,d⟩ := extremes pos f
  have ir : i ≤ r := Nat.le_of_lt_succ (d _ hi).2.1
  have js : f j ≤ f s := Nat.le_of_lt_succ (d _ hj).2.2.2
  obtain ⟨K,le,g⟩ := box_count ih sz (h.sub sub) ir (h _ (sub hr)).1 js
    (h _ (sub hs)).2.1 false true d
  have e (k) (hk : k ∈ K) : C.LR i r (f j) (f s) k := by
    simpa [coord,LR] using g k hk
  suffices ∃ J, C.Allows S f J ∧ #K ≤ #J-1 by
    obtain ⟨J,w,v⟩ := this
    exact ⟨J,w,le.trans (Nat.mul_le_mul_left _ v)⟩
  apply gains ((p:ℤ)-i+f s-f p-1)
  intro k hk
  have u := (high _ hr).1
  have v := (high _ hj).2
  have w := e k hk
  unfold LR at w
  have := w.bound ir js
  exact ⟨by omega,cut_right h hp (fun _ _ _ _ l =>
    ⟨(l _ (sub hi)).1,(l _ (sub hs)).2.2.2⟩) ir (by omega) v js w⟩

lemma plus (h : C.Fits S f) (hp : p ∈ S) (sub : T ⊆ S)
    (low : ∀ x ∈ T, p < x ∧ f x < f p) :
    ∃ J, C.Allows S f J ∧ #T ≤ #(sums S f + J) := by
  let D := fun x : ℕ => (x:ℤ)-p+f p-f x-2
  let J := insert (0:ℤ) (T.image D)
  refine ⟨J,⟨mem_insert_self _ _,?_⟩,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact sweep_zero
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact two_link h hp (sub hx) (low _ hx).1 (low _ hx).2
  refine card_le_card_of_injOn (fun x : ℕ => (x:ℤ)+f x+1+D x)
    (fun _ hx => add_mem_add (sums_mem (sub hx) f) (mem_insert_of_mem (mem_image_of_mem _ hx))) ?_
  intro x _ y _ eq
  dsimp [D] at eq
  omega

lemma minus (h : C.Fits S f) (hp : p ∈ S) (sub : T ⊆ S)
    (high : ∀ x ∈ T, x < p ∧ f p < f x) :
    ∃ J, C.Allows S f J ∧ #T ≤ #(sums S f - J) := by
  let D := fun x : ℕ => (p:ℤ)-x+f x-f p-2
  let J := insert (0:ℤ) (T.image D)
  refine ⟨J,⟨mem_insert_self _ _,?_⟩,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact sweep_zero
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact two_link h (sub hx) hp (high _ hx).1 (high _ hx).2
  refine card_le_card_of_injOn (fun x : ℕ => (x:ℤ)+f x+1-D x)
    (fun _ hx => sub_mem_sub (sums_mem (sub hx) f) (mem_insert_of_mem (mem_image_of_mem _ hx))) ?_
  intro x _ y _ eq
  dsimp [D] at eq
  omega

def Spaced (S : Row) := ∀ x ∈ S, ∀ y ∈ S, x < y → x+2 ≤ y

lemma block_count (ih : InductiveBound.{u} m L) (sz : #S < m) (h : C.Fits S f)
    (sp : Spaced S) (bl : Block f S) :
    ∃ J, C.Allows S f J ∧ #S ≤ 2*L*(#J-1)+#(sums S f) ∧
      #S ≤ #(sums S f+J) + #(sums S f-J) + #(sums S f) := by
  obtain ⟨p,hp,q,hq,e,g⟩ := bl
  let U := S.filter fun x => f x < f p
  let W := S.filter fun x => f q < f x
  let E := S.filter fun x => f x = f p
  have a : U ⊆ S := filter_subset _ _
  have b : W ⊆ S := filter_subset _ _
  have ca : ∀ x ∈ U, p < x ∧ f x < f p := by
    intro x hx
    have := (g _ (a hx)).1
    exact ⟨lt_of_le_of_ne this (by rintro rfl;have := (mem_filter.mp hx).2;omega),
      (mem_filter.mp hx).2⟩
  have cb : ∀ x ∈ W, x < q ∧ f q < f x := by
    intro x hx
    have := (g _ (b hx)).2
    exact ⟨lt_of_le_of_ne this (by rintro rfl;have := (mem_filter.mp hx).2;omega),
      (mem_filter.mp hx).2⟩
  have all : S ⊆ U ∪ W ∪ E := by
    intro x hx
    simp only [U,W,E,mem_filter,mem_union,hx,true_and]
    omega
  have ce : #E ≤ #(sums S f) := by
    refine card_le_card_of_injOn (fun x : ℕ => (x:ℤ)+f x+1)
      (fun _ hx => sums_mem (mem_filter.mp hx).1 _) ?_
    intro x hx y hy eq
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    dsimp at eq
    omega
  obtain ⟨A,ha,la⟩ := left_count ih ((card_le_card a).trans_lt sz) h hp a
    (fun _ hx => ⟨sp _ hp _ (a hx) (ca _ hx).1,(ca _ hx).2⟩)
  obtain ⟨B,hb,lb⟩ := right_count ih ((card_le_card b).trans_lt sz) h hq b
    (fun _ hx => ⟨sp _ (b hx) _ hq (cb _ hx).1,(cb _ hx).2⟩)
  obtain ⟨D,hd,ld⟩ := plus h hp a ca
  obtain ⟨F,hf,lf⟩ := minus h hq b cb
  let J := (A ∪ B) ∪ (D ∪ F)
  have s : A ∪ B ⊆ J := subset_union_left
  have t : D ∪ F ⊆ J := subset_union_right
  have := (card_le_card all).trans (card_union_le _ _)
  have := card_union_le U W
  refine ⟨J,(ha.union hb).union (hd.union hf),?_,?_⟩
  · have u := la.trans (Nat.mul_le_mul_left L (Nat.sub_le_sub_right (card_le_card
      (subset_union_left.trans s)) 1))
    have w := lb.trans (Nat.mul_le_mul_left L (Nat.sub_le_sub_right (card_le_card
      (subset_union_right.trans s)) 1))
    rw [Nat.mul_assoc]
    omega
  have u := ld.trans (card_le_card (add_subset_add (Subset.refl _) (subset_union_left.trans t)))
  have w := lf.trans (card_le_card (sub_subset_sub (Subset.refl _) (subset_union_right.trans t)))
  omega
end CycleLengths.Links.Tracks
