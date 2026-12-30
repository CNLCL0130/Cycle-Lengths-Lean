import CycleLengths.ManyStarts
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι κ : Type*} {S : Finset ι} {X Y : ι → ℕ} {U V : κ → ℕ} {n : ℕ}
  {C D F W : Row} {i j : ι × Bool}

def liftPair (f : ι → κ) (v : ι × ι) := (f v.1,f v.2)

theorem Middle.map {P : ι × ι → Prop} {Q : κ × κ → Prop} {z : ι × ι}
    (h : Middle P X Y z) (f : ι → κ) (inQ : ∀ p, P p → Q (liftPair f p))
    (step : ∀ p q o, P p → P q → groupStep X Y o p q → groupStep U V o (liftPair f p) (liftPair f q)) :
    Middle Q U V (liftPair f z) := by
  obtain ⟨m,o,a,b,c,d,r,s,t,u,l,v,w,e⟩ := h
  exact ⟨inQ _ m,o,_,_,_,_,inQ _ r,inQ _ s,inQ _ t,inQ _ u,
    step _ _ _ r s l,step _ _ _ s m v,step _ _ _ m t w,step _ _ _ t u e⟩

lemma Finer.trans (a : Finer n C D) (b : Finer n D F) : Finer n C F :=
  fun i hi j hj l => a _ hi _ hj (b i hi j hj l)

lemma Finer.refl (n : ℕ) (D : Row) : Finer n D D := fun _ _ _ _ e => e

structure Zones (n : ℕ) (W F : Row) (g : ℕ → ℕ) : Prop where
  mono : Monotone g
  within : ∀ x<n, ∀ y<n, g x=g y → level W x=level W y
  whole : ∀ x<n, ∀ y<n, level F x=level F y → g x=g y

def pairIn (S : Finset ι) (X Y : ι → ℕ) (g : ℕ → ℕ) (a b c : ℕ) (p : (ι × Bool) × (ι × Bool)) :=
  p.1 ∈ directions S ∧ p.2 ∈ directions S ∧
    g (endpoint X Y p.1)=a ∧ g (endpoint X Y p.2)=a ∧
    g (endpoint X Y (opposite p.1))=b ∧ g (endpoint X Y (opposite p.2))=c

def Frame (S : Finset ι) (X Y : ι → ℕ) (n : ℕ) (W F : Row) (i j : ι × Bool) :=
  ∃ g a b c, Zones n W F g ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Middle (pairIn S X Y g a b c) (startCell X Y F) (endCell X Y F) (i,j)

lemma earlier_imp {o : Bool} {a b c d : ℕ} (w : earlier o a b)
    (x : a<b → c<d) (y : b<a → d<c) : earlier o c d := by
  cases o
  · exact y w
  exact x w

lemma group_lift {U V : ι → ℕ} {o : Bool × Bool} {p q : ι × ι}
    (h : groupStep X Y o p q)
    (x : ∀ i ∈ ({p.1,p.2} : Set ι), ∀ j ∈ ({q.1,q.2} : Set ι), X i<X j → U i<U j)
    (y : ∀ i ∈ ({p.1,p.2,q.1,q.2} : Set ι), ∀ j ∈ ({p.1,p.2,q.1,q.2} : Set ι), Y i<Y j → V i<V j) :
    groupStep U V o p q := by
  obtain ⟨l,a,b⟩ := h
  refine ⟨max_lt (lt_min ?_ ?_) (lt_min ?_ ?_),earlier_imp a ?_ ?_,earlier_imp b ?_ ?_⟩
  · exact x _ (by simp) _ (by simp) (by omega : X p.1 < X q.1)
  · exact x _ (by simp) _ (by simp) (by omega : X p.1 < X q.2)
  · exact x _ (by simp) _ (by simp) (by omega : X p.2 < X q.1)
  · exact x _ (by simp) _ (by simp) (by omega : X p.2 < X q.2)
  all_goals exact y _ (by simp) _ (by simp)

lemma diff_over (m : Matching S X Y n) (f : Finer n W C)
    (l : ∀ i ∈ S, level W (X i)<level W (Y i)) (hi : i ∈ directions S) :
    startCell X Y C i ≠ endCell X Y C i := by
  obtain ⟨a,b⟩ := i
  have u := (mem_product.mp hi).1
  have p := f.lt (m.fit _ u).1 (m.fit _ u).2 (l _ u)
  cases b
  · exact p.ne
  exact p.ne'

theorem Pivot.frame (v : Pivot S X Y C D i j) (m : Matching S X Y n) (wc : Finer n W C)
    (cd : Finer n C D) (df : Finer n D F) (l : ∀ i ∈ S, level W (X i)<level W (Y i))
    (ne : endCell X Y C i ≠ endCell X Y C j) : Frame S X Y n W F i j := by
  have s (p) (h : p ∈ modelPairs S X Y C D i j) :
      pairIn S X Y (level C) (startCell X Y C i) (endCell X Y C i) (endCell X Y C j) p := by
    obtain ⟨a,b,c,d,e,_⟩ := mem_filter.mp h
    exact ⟨(mem_product.mp a).1,(mem_product.mp a).2,b,c,d,e⟩
  have z := s _ v.1
  have h : startCell X Y C i ≠ endCell X Y C j := by
    have eq : startCell X Y C j=startCell X Y C i := z.2.2.2.1
    rw [← eq]
    exact diff_over m wc l z.2.1
  refine ⟨level C,_,_,_,⟨level_mono C,wc,cd.trans df⟩,diff_over m wc l z.1,h,ne,?_⟩
  apply Middle.map v id s
  intro p q o hp hq g
  have a := s _ hp
  have b := s _ hq
  have u : ({p.1,p.2,q.1,q.2} : Set (ι × Bool)) ⊆ ↑(directions S) := by
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    exact ⟨a.1,a.2.1,b.1,b.2.1⟩
  apply group_lift g
  · intro x hx y hy
    have t : x ∈ directions S := u (by simp at hx ⊢;tauto)
    have w : y ∈ directions S := u (by simp at hy ⊢;tauto)
    exact df.lt (endpoint_fit m t) (endpoint_fit m w)
  intro x hx y hy
  exact df.lt (endpoint_fit m (opposite_in (u hx))) (endpoint_fit m (opposite_in (u hy)))
end CycleLengths.Shorten
