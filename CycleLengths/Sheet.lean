import CycleLengths.Wrap
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh Paired
open scoped Pointwise

structure Sheet where
  I : Row
  a : ℕ → ℕ
  w : ℕ → ℕ
  k : ℕ → ℕ
  T : ℕ → Row
  J : ℕ → Row

def Sheet.empty : Sheet := ⟨∅,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => ∅,fun _ => ∅⟩
variable {V : Type*} {G : SimpleGraph V} {n h s t z b r m l e : ℕ} {P : Segment G n}
  {X : Duo n} {Y : Slice n} {K : Row} {D : Sheet}

lemma Saving.strict (v : P.Saving s t z) (lt : s<t) (bd : t ≤ n) : s+z<t := by
  obtain ⟨a,eq,p,hp,w,_⟩ := v
  have pos : a ≠ 0 := fun q => ne_of_lt lt
    (P.inj _ _ (lt.le.trans bd) bd (p.eq_of_length_eq_zero (w.trans q)))
  omega

structure Sheet.Valid (D : Sheet) (P : Segment G n) (Y : Slice n) (h s m l : ℕ) : Prop where
  start : P.Saving Y.lo Y.hi s
  key : ∀ i ∈ D.I, Y.lo ≤ i
  size : #D.I=l
  mass : ∑ i ∈ D.I, D.k i=m
  spec : ∀ i ∈ D.I, Specs (D.a i) (D.k i) coeff (D.T i) (D.J i)
  cap : ∀ i ∈ D.I, D.a i+1 ≤ h
  fit : ∀ i ∈ D.I, s+D.a i ≤ D.w i ∧ Y.lo+D.w i ≤ Y.hi
  order : ∀ i ∈ D.I, ∀ j ∈ D.I, i < j → D.w j+D.a i ≤ D.w i
  reach : ∀ i ∈ D.I, ∀ t ∈ D.T i, ∀ y ∈ ∑ j ∈ prev D.I i, D.J j,
    ∃ v, v+t=D.w i+y ∧ P.Saving Y.lo Y.hi v

lemma Sheet.initial (w : P.Saving Y.lo Y.hi z) (h : ℕ) : empty.Valid P Y h z 0 0 := by
  refine ⟨w,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [empty]

def AllowsOffset (P : Segment G n) (Y : Slice n) (r : ℕ) :=
  ∀ v, P.Saving Y.lo Y.hi v → r+v ∈ P.savings

lemma Sheet.Valid.run (u : D.Valid P Y h s m l) (off : P.AllowsOffset Y r) :
    Run D.I (r+s) (r+(Y.hi-Y.lo)) coeff h D.a (fun i => r+D.w i) D.k D.T D.J P.savings := by
  refine ⟨u.spec,u.cap,?_,?_,?_⟩
  · intro i hi
    have := u.fit i hi;omega
  · intro i hi j hj lt
    have := u.order i hi j hj lt;omega
  intro i hi t ht y hy
  obtain ⟨v,hv,g⟩ := u.reach i hi t ht y hy
  rw [show r+D.w i+y-t=r+v by omega]
  exact off _ g

lemma Sheet.Valid.account (u : D.Valid P Y h s m l) (off : P.AllowsOffset Y r)
    (bp : 0<b) (hp : 0<h) (endpt : Y.hi-Y.lo ≤ t+h) :
    Account P.savings (r+s) (r+t) h m (l*tax b coeff h+Paired.charge b coeff h) := by
  have v := (u.run off).account (t:=r+t) bp (by decide) hp (by omega)
  rwa [u.mass,u.size] at v

noncomputable def Sheet.push (D : Sheet) (P : Segment G n) (X : Duo n) (K : Row) (e : ℕ) : Sheet :=
  ⟨insert X.L.lo D.I,Function.update D.a X.L.lo X.width,
    Function.update (fun i => e+D.w i) X.L.lo (X.R.hi-X.L.lo),
    Function.update D.k X.L.lo (X.count K),Function.update D.T X.L.lo (P.throughSet X),
    Function.update D.J X.L.lo (P.dual X)⟩

lemma prev_zero {I : Row} {x : ℕ} (lt : ∀ i ∈ I, x < i) (U : ℕ → Row) :
    ∑ j ∈ prev (insert x I) x, U j = {0} := by
  have : prev (insert x I) x = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨v,u⟩ := mem_filter.mp hi
    rcases mem_insert.mp v with rfl|v
    · omega
    exact not_lt.mpr (lt _ v).le u
  rw [this,sum_empty];rfl

lemma prev_more {I : Row} {x i : ℕ} (lt : ∀ i ∈ I, x < i) (hi : i ∈ I)
    (U : ℕ → Row) (A : Row) :
    (∑ j ∈ prev (insert x I) i, Function.update U x A j)=A+∑ j ∈ prev I i, U j := by
  have ne (j) (hj : j ∈ I) : j ≠ x := (lt j hj).ne'
  have : prev (insert x I) i = insert x (prev I i) := by
    simp [prev,filter_insert,lt i hi]
  have out : x ∉ prev I i := fun m => ne x (mem_filter.mp m).1 rfl
  rw [this,sum_insert out,Function.update_self]
  exact congrArg (A+·) (sum_congr rfl fun _ e => Function.update_of_ne (ne _ (mem_filter.mp e).1) _ _)
end CycleLengths.Segment
