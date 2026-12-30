import CycleLengths.PairBands
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh Paired
variable {V : Type*} {G : SimpleGraph V} {n h m l s t b r i j u v g d : ℕ} {P : Segment G n}
  {X Y Z : Slice n} {K : Row} {I J : Finset (Slice n)} {f : Slice n → ℕ}

/-- Nonalternating groups are represented by nesting and concatenation. The numerical
indices are the total number of counted vertices on pairs, the number of pairs,
and the number of nonempty groups. -/
inductive Layout (P : Segment G n) (K : Row) (h : ℕ) :
    Slice n → Finset (Slice n) → ℕ → ℕ → ℕ → Prop
  | flat {Y I} (fit : FitsGap I Y.lo Y.hi) : Layout P K h Y I 0 0 0
  | grow {X Y I m l g} (p : Layout P K h X I m l g) (left : Y.lo ≤ X.lo)
      (right : X.hi ≤ Y.hi) : Layout P K h Y I m l g
  | join {X Y Z I J m l g u v d} (p : Layout P K h X I m l g)
      (q : Layout P K h Y J u v d) (dis : Disjoint I J)
      (left : Z.lo ≤ X.lo) (sep : X.hi ≤ Y.lo) (right : Y.hi ≤ Z.hi) :
      Layout P K h Z (I ∪ J) (m+u) (l+v) (g+d)
  | nest {X Y I J m l g u v} (p : Layout P K h X I m l g) (q : P.Band K h X Y J u v)
      (dis : Disjoint J I) (pos : 0<v) :
      Layout P K h Y (J ∪ I) (m+u) (l+v) (g+1)

def pairError (l g b h : ℕ) := l*tax b coeff h+g*Paired.charge b coeff h

structure Done (P : Segment G n) (Y : Slice n) (h s t m e : ℕ) : Prop where
  start : P.Saving Y.lo Y.hi s
  finish : P.Saving Y.lo Y.hi t
  le : s ≤ t
  cover : ∀ r, P.AllowsOffset Y r → Account P.savings (r+s) (r+t) h m e

lemma Done.grow (p : P.Done X h s t m l) (left : Y.lo ≤ X.lo) (right : X.hi ≤ Y.hi) :
    P.Done Y h s t m l :=
  ⟨p.start.extend left right Y.bound,p.finish.extend left right Y.bound,p.le,
    fun r off => p.cover r fun _ a => off _ (a.extend left right Y.bound)⟩

lemma join_over (a : P.Saving X.lo X.hi s) (w : P.Saving Y.lo Y.hi u)
    (left : Z.lo ≤ X.lo) (sep : X.hi ≤ Y.lo) (right : Y.hi ≤ Z.hi) :
    P.Saving Z.lo Z.hi (s+u) :=
  (a.extend left sep (Y.order.trans Y.bound)).join (w.extend le_rfl right Z.bound)

lemma Done.join (p : P.Done X h s t m l) (q : P.Done Y h u v i j)
    (left : Z.lo ≤ X.lo) (sep : X.hi ≤ Y.lo) (right : Y.hi ≤ Z.hi) :
    P.Done Z h (s+u) (t+v) (m+i) (l+j) := by
  refine ⟨join_over p.start q.start left sep right,join_over p.finish q.finish left sep right,
    Nat.add_le_add p.le q.le,?_⟩
  intro r off
  have a := p.cover (r+u) (by
    intro k hk
    rw [Nat.add_right_comm,Nat.add_assoc]
    exact off _ (join_over hk q.start left sep right))
  have w := q.cover (r+t) (by
    intro k hk
    rw [Nat.add_assoc]
    exact off _ (join_over p.finish hk left sep right))
  rw [Nat.add_right_comm r u s,Nat.add_right_comm r u t] at a
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact a.add w (Nat.add_le_add_right (Nat.add_le_add_left p.le _) _) (Nat.add_le_add_left q.le _)

lemma Done.nest (p : P.Done X h s t m l) (q : P.Band K h X Y J u v) (w : P.Prepared J f)
    (pos : 0<v) (bp : 0<b) (hp : 0<h) :
    ∃ z, P.Done Y h ((∑ x ∈ J, f x)+s) z (m+u)
      (l+(v*tax b coeff h+Paired.charge b coeff h)) := by
  obtain ⟨z,le,a,c⟩ := q.process w p.finish pos bp hp
  have sz := Nat.add_le_add_left p.le (∑ x ∈ J, f x)
  refine ⟨z,q.pad w p.start,a,sz.trans le,?_⟩
  intro r off
  have x := p.cover (r+∑ i ∈ J, f i) (by
    intro k hk
    rw [Nat.add_assoc]
    exact off _ (q.pad w hk))
  rw [Nat.add_assoc,Nat.add_assoc] at x
  exact x.add (c r off) (Nat.add_le_add_left sz _) (Nat.add_le_add_left le _)

theorem Layout.execute (q : P.Layout K h Y I m l g) (w : P.Prepared I f)
    (bp : 0<b) (hp : 0<h) :
    ∃ t, P.Done Y h (∑ x ∈ I, f x) t m (pairError l g b h) := by
  induction q with
  | @flat Y I fit =>
    have s := w.fill fit Y.bound
    exact ⟨_,s,s,le_rfl,fun _ _ => Account.zero _ _ _ _ _⟩
  | grow _ l r ih =>
    obtain ⟨t,d⟩ := ih w
    exact ⟨t,d.grow l r⟩
  | join _ _ dis l sep r i₁ i₂ =>
    obtain ⟨ta,a⟩ := i₁ (w.sub subset_union_left)
    obtain ⟨tc,c⟩ := i₂ (w.sub subset_union_right)
    rw [sum_union dis]
    refine ⟨ta+tc,?_⟩
    convert a.join c l sep r using 1
    unfold pairError
    rw [Nat.add_mul,Nat.add_mul];omega
  | nest _ q dis pos ih =>
    obtain ⟨_,a⟩ := ih (w.sub subset_union_right)
    obtain ⟨z,c⟩ := a.nest q (w.sub subset_union_left) pos bp hp
    rw [sum_union dis]
    refine ⟨z,?_⟩
    convert c using 1
    unfold pairError
    rw [Nat.add_mul,Nat.add_mul,one_mul];omega

theorem Layout.process (q : P.Layout K h Y I m l g) (w : P.Prepared I f)
    (bp : 0<b) (hp : 0<h) :
    Account P.savings (∑ x ∈ I, f x) n h m (pairError l g b h) := by
  obtain ⟨t,d⟩ := q.execute w bp hp
  have v := d.cover 0 (by
    intro x hx
    rw [zero_add]
    exact (hx.extend (Nat.zero_le _) Y.bound le_rfl).full)
  rw [zero_add,zero_add] at v
  have := d.finish.bound
  have := Y.bound
  exact v.mono le_rfl (by omega)
end CycleLengths.Segment
