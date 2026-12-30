import CycleLengths.Enclose
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh Paired
variable {V : Type*} {G : SimpleGraph V} {n h m l s t b r i j : ℕ} {P : Segment G n}
  {X : Duo n} {Y Z : Slice n} {K : Row} {I : Finset (Slice n)} {f : Slice n → ℕ}

def FitsGap (I : Finset (Slice n)) (a b : ℕ) :=
  a ≤ b ∧ ∀ i ∈ I, a ≤ i.lo ∧ i.hi ≤ b

structure Prepared (P : Segment G n) (I : Finset (Slice n)) (f : Slice n → ℕ) : Prop where
  sep : Ordered I Slice.lo Slice.hi
  save : ∀ i ∈ I, P.Saving i.lo i.hi (f i)

lemma Prepared.sub (w : P.Prepared I f) {B} (s : B ⊆ I) : P.Prepared B f :=
  ⟨w.sep.sub s,fun _ g => w.save _ (s g)⟩

lemma Prepared.fill (w : P.Prepared I f) (fit : FitsGap I i j) (bd : j ≤ n) :
    P.Saving i j (∑ x ∈ I, f x) := by
  apply join_savings (U:=fun x => {f x}) w.sep fit.1 bd
    (fun x hx => ⟨(fit.2 x hx).1,x.order,(fit.2 x hx).2⟩)
  · intro x hx a ha
    rw [mem_singleton.mp ha];exact w.save _ hx
  exact sum_iff.mpr ⟨f,fun _ _ => mem_singleton_self _,rfl⟩

/-- Starting from Y, add successive interval pairs of one group, from the inside out.
B and C collect the intervening single intervals on the two sides. -/
inductive Band (P : Segment G n) (K : Row) (h : ℕ) (Y : Slice n) :
    Slice n → Finset (Slice n) → ℕ → ℕ → Prop
  | base : Band P K h Y Y ∅ 0 0
  | step {Z I m l} (u : Band P K h Y Z I m l) (X : Duo n) (v : P.Live X K h)
      (B C : Finset (Slice n)) (left : FitsGap B X.L.hi Z.lo) (right : FitsGap C Z.hi X.R.lo)
      (sep : 0<l → X.L.hi < Z.lo ∧ Z.hi < X.R.lo)
      (d : Disjoint B C) (out : Disjoint (B ∪ C) I) :
      Band P K h Y X.outer ((B ∪ C) ∪ I) (X.count K+m) (l+1)

lemma Live.close (v : P.Live X K h) (a : P.Saving X.L.lo X.R.hi s) :
    ∃ t, s ≤ t ∧ P.Saving X.L.lo X.R.hi t ∧ X.R.hi-X.L.lo ≤ t+h := by
  obtain ⟨k,hk⟩ := v.exists
  have w := through_save v hk
  have := v.spec.link k hk
  have := v.size
  rcases le_total s (X.R.hi-X.L.lo-k) with l|l
  · exact ⟨_,l,w,by omega⟩
  exact ⟨_,le_rfl,a,by omega⟩

theorem Band.build (q : P.Band K h Y Z I m l) (w : P.Prepared I f) (z : P.Saving Y.lo Y.hi s) :
    ∃ D : Sheet, D.Valid P Z h ((∑ i ∈ I, f i)+s) m l ∧
    ∃ t, (∑ i ∈ I, f i)+s ≤ t ∧ P.Saving Z.lo Z.hi t ∧
      (0<l → Z.hi-Z.lo ≤ t+h) := by
  induction q with
  | base =>
    rw [sum_empty,zero_add]
    exact ⟨Sheet.empty,Sheet.initial z h,s,le_rfl,z,by simp⟩
  | @step Z I m l q X v B C left right sep d out ih =>
    obtain ⟨D,u,_⟩ := ih (w.sub subset_union_right)
    have g := w.sub (show B ∪ C ⊆ _ from subset_union_left)
    have a := (g.sub subset_union_left).fill left (Z.order.trans Z.bound)
    have b := (g.sub subset_union_right).fill right (X.R.order.trans X.R.bound)
    have t := u.enclose v a b (fun e => (sep e).1)
    rw [sum_union out,sum_union d,Nat.add_assoc _ (∑ x ∈ I, f x)]
    obtain ⟨x,hx,p,sz⟩ := v.close t.start
    exact ⟨_,t,x,hx,p,fun _ => sz⟩

theorem Band.process (q : P.Band K h Y Z I m l) (w : P.Prepared I f)
    (z : P.Saving Y.lo Y.hi s) (pos : 0<l) (bp : 0<b) (hp : 0<h) :
    ∃ t, (∑ i ∈ I, f i)+s ≤ t ∧ P.Saving Z.lo Z.hi t ∧
      ∀ r, P.AllowsOffset Z r →
      Account P.savings (r+((∑ i ∈ I, f i)+s)) (r+t) h m
        (l*tax b coeff h+Paired.charge b coeff h) := by
  obtain ⟨D,u,t,le,sv,g⟩ := q.build w z
  exact ⟨t,le,sv,fun _ v => u.account v bp hp (g pos)⟩

lemma Band.pad (q : P.Band K h Y Z I m l) (w : P.Prepared I f) (z : P.Saving Y.lo Y.hi s) :
    P.Saving Z.lo Z.hi ((∑ i ∈ I, f i)+s) := by
  obtain ⟨_,u,_⟩ := q.build w z
  exact u.start
end CycleLengths.Segment
