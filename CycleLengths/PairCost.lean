import CycleLengths.Twins
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
open scoped Pointwise
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {C : Tracks G a b}
    {S T : Row} {f : ℕ → ℕ} {m L p x y u v i j r s : ℕ} {z k t : ℤ}

lemma pair_cross (l : C.LR i x y s k) (g : C.RL u r j v t)
    (xu : x < u) (vy : v < y) (ix : i ≤ x) (ur : u ≤ r) (jv : j ≤ v) (ys : y ≤ s) : C.Pair i j r s (k+t) := by
  unfold RL at g
  unfold LR at l
  exact ⟨false,k,t,_,_,_,_,rfl,l,g.flip,(by simp only [span];intros;omega),
    (by simp only [span];intros;omega),(by simp only [span];intros;omega),
    (by simp only [span];intros;omega)⟩

lemma double_left {d e : ℕ} (h : C.Fits S f) (px : x ∈ S)
    (bounds : ∀ i j r s, Inside S f i j r s → y < r ∧ j ≤ f u)
    (xy : x < d) (dy : d ≤ y) (uv : f u ≤ e) (ev : e < f x)
    (w : C.RL d y (f u) e z) :
    C.Double S f ((y:ℤ)-x+f x-f u-1-z) := by
  intro i j r s _ ra _ sb bnd
  have a1 := bnd _ px
  obtain ⟨a2,a3⟩ := bounds _ _ _ _ bnd
  obtain ⟨p,q,ed⟩ := h _ px
  have l := (simple p q ed).1
  have g := pair_cross (l.extend a1.1 (show f x ≤ s by omega) p sb)
    (w.extend (show y ≤ r by omega) a3 ra (by omega) dy uv) xy ev (by omega) (by omega) (by omega) (by omega)
  convert g using 1
  omega

lemma double_right {d e : ℕ} (h : C.Fits S f) (py : y ∈ S)
    (bounds : ∀ i j r s, Inside S f i j r s → i ≤ x ∧ f v < s)
    (xd : x ≤ d) (dy : d < y) (ue : f y < e) (ev : e ≤ f v)
    (w : C.LR x d e (f v) z) :
    C.Double S f ((y:ℤ)-x+f v-f y-1-z) := by
  intro i j r s _ ra _ sb bnd
  have a1 := bnd _ py
  obtain ⟨a2,a3⟩ := bounds _ _ _ _ bnd
  obtain ⟨p,q,ed⟩ := h _ py
  have l := (simple p q ed).2
  have g := pair_cross (w.extend a2 (show f v ≤ s by omega) (by omega) sb)
    (l.extend (show y ≤ r by omega) a1.2.2.1 ra q le_rfl le_rfl) dy ue (by omega) (by omega) (by omega) (by omega)
  convert g using 1
  omega

def Provides (C : Tracks G a b) (S : Row) (f : ℕ → ℕ) (J : Finset ℤ) :=
  0 ∈ J ∧ ∀ z ∈ J, 0 ≤ z ∧ C.Double S f z

variable {J K : Finset ℤ}
lemma Provides.add (h : C.Provides S f J) (g : C.Provides T f K)
    (ns : S.Nonempty) (nt : T.Nonempty) (d : Before f S T) :
    C.Provides (S ∪ T) f (J+K) := by
  refine ⟨by simpa using add_mem_add h.1 g.1,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  exact ⟨add_nonneg (h.2 _ hx).1 (g.2 _ hy).1,(h.2 _ hx).2.add (g.2 _ hy).2 ns nt d⟩

lemma Provides.realize (h : C.Provides S f J) (g : C.Fits S f) : #J ≤ #C.costs := by
  apply card_le_card_of_injOn Int.toNat
  · intro z hz
    obtain ⟨p,m⟩ := h.2 _ hz
    rw [cost_iff,Int.toNat_of_nonneg p]
    simpa using m 0 0 a b (Nat.zero_le _) le_rfl (Nat.zero_le _) le_rfl
      (fun _ hx => ⟨Nat.zero_le _,Nat.lt_succ_of_le (g _ hx).1,Nat.zero_le _,
        Nat.lt_succ_of_le (g _ hx).2.1⟩)
  intro x hx y hy e
  have := (h.2 _ hx).1
  have := (h.2 _ hy).1
  omega

lemma zero_provides : C.Provides S f {0} := by
  refine ⟨mem_singleton_self _,?_⟩
  intro x hx
  rw [mem_singleton.mp hx]
  exact ⟨le_rfl,zero_double⟩

lemma Provides.union {A B : Finset ℤ} (h : C.Provides S f A) (g : C.Provides S f B) :
    C.Provides S f (A ∪ B) :=
  ⟨mem_union_left _ h.1,fun x hx => (mem_union.mp hx).elim (h.2 x) (g.2 x)⟩

lemma twin_gains {K : Row} (d : ℤ) (h : ∀ k ∈ K, 0 < d - (k:ℤ) ∧ C.Double S f (d-k)) :
    ∃ J, C.Provides S f J ∧ #K ≤ #J - 1 := by
  let A := K.image (fun k : ℕ => d-(k:ℤ))
  have e : #A = #K := card_image_of_injOn (by intro x _ y _ eq;dsimp at eq;omega)
  have pos (t : ℤ) (ht : t ∈ A) : 0 < t ∧ C.Double S f t := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    exact h k hk
  have out : (0:ℤ) ∉ A := fun g => (lt_irrefl 0) (pos 0 g).1
  refine ⟨insert 0 A,⟨mem_insert_self _ _,?_⟩,by rw [card_insert_of_not_mem out,e];omega⟩
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact ⟨le_rfl,zero_double⟩
  exact ⟨(pos z hz).1.le,(pos z hz).2⟩

lemma left_twins (ih : InductiveBound.{u} m L) (sz : #T < m) (h : C.Fits S f)
    (hp : p ∈ S) (sub : T ⊆ S) (low : ∀ x ∈ T, p+2 ≤ x ∧ f x < f p) :
    ∃ J, C.Provides S f J ∧ #T ≤ L*(#J-1) := by
  rcases T.eq_empty_or_nonempty with rfl|pos
  · exact ⟨_,zero_provides,by simp⟩
  obtain ⟨i,hi,j,hj,r,hr,s,hs,d⟩ := extremes pos f
  have ir : i ≤ r := Nat.le_of_lt_succ (d _ hi).2.1
  have js : f j ≤ f s := Nat.le_of_lt_succ (d _ hj).2.2.2
  obtain ⟨K,le,g⟩ := box_count ih sz (h.sub sub) ir (h _ (sub hr)).1 js
    (h _ (sub hs)).2.1 true false d
  have e (k) (hk : k ∈ K) : C.RL i r (f j) (f s) k := by
    simpa [coord,RL] using g k hk
  suffices ∃ J, C.Provides S f J ∧ #K ≤ #J-1 by
    obtain ⟨J,w,v⟩ := this
    exact ⟨J,w,le.trans (Nat.mul_le_mul_left _ v)⟩
  apply twin_gains ((r:ℤ)-p+f p-f j-1)
  intro k hk
  have u := (low _ hi).1
  have v := (low _ hs).2
  have w := e k hk
  unfold RL at w
  have := w.bound ir js
  exact ⟨by omega,double_left h hp (fun _ _ _ _ l =>
    ⟨(l _ (sub hr)).2.1,(l _ (sub hj)).2.2.1⟩) (by omega) ir js v w⟩

lemma right_twins (ih : InductiveBound.{u} m L) (sz : #T < m) (h : C.Fits S f)
    (hp : p ∈ S) (sub : T ⊆ S) (high : ∀ x ∈ T, x+2 ≤ p ∧ f p < f x) :
    ∃ J, C.Provides S f J ∧ #T ≤ L*(#J-1) := by
  rcases T.eq_empty_or_nonempty with rfl|pos
  · exact ⟨_,zero_provides,by simp⟩
  obtain ⟨i,hi,j,hj,r,hr,s,hs,d⟩ := extremes pos f
  have ir : i ≤ r := Nat.le_of_lt_succ (d _ hi).2.1
  have js : f j ≤ f s := Nat.le_of_lt_succ (d _ hj).2.2.2
  obtain ⟨K,le,g⟩ := box_count ih sz (h.sub sub) ir (h _ (sub hr)).1 js
    (h _ (sub hs)).2.1 false true d
  have e (k) (hk : k ∈ K) : C.LR i r (f j) (f s) k := by
    simpa [coord,LR] using g k hk
  suffices ∃ J, C.Provides S f J ∧ #K ≤ #J-1 by
    obtain ⟨J,w,v⟩ := this
    exact ⟨J,w,le.trans (Nat.mul_le_mul_left _ v)⟩
  apply twin_gains ((p:ℤ)-i+f s-f p-1)
  intro k hk
  have u := (high _ hr).1
  have v := (high _ hj).2
  have w := e k hk
  unfold LR at w
  have := w.bound ir js
  exact ⟨by omega,double_right h hp (fun _ _ _ _ l =>
    ⟨(l _ (sub hi)).1,(l _ (sub hs)).2.2.2⟩) ir (by omega) v js w⟩

end CycleLengths.Links.Tracks
