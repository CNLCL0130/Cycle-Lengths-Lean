import CycleLengths.SliceSupport
import CycleLengths.Windows
namespace CycleLengths.Arrangement
open Finset SimpleGraph Mesh Segment Shorten
variable {ι κ V : Type*} {G : SimpleGraph V} {n h : ℕ} {P : Segment G n}
    {X Y Z K : Row} {I : Finset Row} {F : Finset ι} {L R : ι → Row} {tag : ι → κ}
    {a b : Slice n} {D : Duo n}

structure Piece (n : ℕ) (X : Row) : Prop where
  ne : X.Nonempty
  solid : Solid X
  fit : X ⊆ range (n+1)

def Ahead (X Y : Row) := ∀ x ∈ X, ∀ y ∈ Y, x<y

def Wraps (L R : ι → Row) (i j : ι) := Ahead (L i) (L j) ∧ Ahead (R j) (R i)

structure NestedRows (F : Finset ι) (L R : ι → Row) (tag : ι → κ) : Prop where
  order : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
    Ahead (R i) (L j) ∨ Ahead (R j) (L i) ∨ Wraps L R i j ∨ Wraps L R j i
  different : ∀ i ∈ F, ∀ j ∈ F, Ahead (R i) (L j) → tag i ≠ tag j
  grouped : ∀ i ∈ F, ∀ k ∈ F, ∀ j ∈ F, tag i=tag k → tag i ≠ tag j →
    Wraps L R i k → Wraps L R i j → Wraps L R k j

structure Scheme (P : Segment G n) (K : Row) (h : ℕ) (I : Finset Row) (F : Finset ι)
    (L R : ι → Row) (tag : ι → κ) : Prop where
  nested : NestedRows F L R tag
  pair : ∀ i ∈ F, Piece n (L i) ∧ Piece n (R i) ∧ Ahead (L i) (R i) ∧ #(L i)+#(R i) ≤ h ∧
    Supports P K (L i ∪ R i) ∧ ∃ x ∈ L i, ∃ y ∈ R i, G.Adj (P.v x) (P.v y)
  single : ∀ x ∈ I, Piece n x ∧ #x ≤ h ∧ Supports P K x
  unique : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint x y
  separate : ∀ i ∈ F, ∀ x ∈ I, Disjoint x (L i) ∧ Disjoint x (R i)
  cover : ∀ x ∈ K, (∃ t ∈ I, x ∈ t) ∨ ∃ i ∈ F, x ∈ L i ∪ R i

lemma Ahead.trans (l : Ahead X Y) (r : Ahead Y Z) (y : Y.Nonempty) : Ahead X Z := by
  obtain ⟨i,m⟩ := y
  exact fun _ a _ b => (l _ a _ m).trans (r _ m _ b)

lemma Ahead.dis (l : Ahead X Y) : Disjoint X Y :=
  disjoint_left.mpr fun i h m => lt_irrefl i (l i h i m)

lemma Piece.slice (t : Piece n X) : ∃ a : Slice n, a.row=X := by
  let a := X.min' t.ne
  let b := X.max' t.ne
  have p : a ∈ X := X.min'_mem t.ne
  have q : b ∈ X := X.max'_mem t.ne
  exact ⟨⟨a,b,X.min'_le _ q,Nat.le_of_lt_succ (mem_range.mp (t.fit q))⟩,
    Subset.antisymm (t.solid _ p _ q) (fun _ v => mem_Icc.mpr ⟨X.min'_le _ v,X.le_max' _ v⟩)⟩

lemma ahead_row : Ahead a.row b.row ↔ a.hi<b.lo := by
  constructor
  · exact fun h => h _ (mem_Icc.mpr ⟨a.order,le_rfl⟩) _ (mem_Icc.mpr ⟨le_rfl,b.order⟩)
  exact fun h _ x _ y => ((mem_Icc.mp x).2.trans_lt h).trans_le (mem_Icc.mp y).1

lemma Piece.duo (u : Piece n X) (v : Piece n Y) (l : Ahead X Y) :
    ∃ D : Duo n, D.L.row=X ∧ D.R.row=Y := by
  obtain ⟨a,rfl⟩ := u.slice
  obtain ⟨b,rfl⟩ := v.slice
  exact ⟨⟨a,b,ahead_row.mp l⟩,rfl,rfl⟩

lemma separate_row (d : Disjoint a.row b.row) : a.hi<b.lo ∨ b.hi<a.lo := by
  by_contra! t
  have := a.order
  have := b.order
  exact disjoint_left.mp d (mem_Icc.mpr (show a.lo ≤ max a.lo b.lo ∧ max a.lo b.lo ≤ a.hi by omega))
    (mem_Icc.mpr (by omega))

lemma row_away (u : Disjoint a.row D.L.row) (v : Disjoint a.row D.R.row) : Away a D := by
  have := separate_row u
  have := separate_row v
  unfold Away;tauto

lemma NestedRows.laminar {Q : ι → Duo n} (v : NestedRows F L R tag)
    (p : ∀ i ∈ F, (Q i).L.row=L i) (q : ∀ i ∈ F, (Q i).R.row=R i) :
    Laminar F Q tag := by
  have before (i) (hi : i ∈ F) (j) (hj : j ∈ F) : Ahead (R i) (L j) ↔ BeforePair (Q i) (Q j) := by
    rw [← q _ hi,← p _ hj,ahead_row];rfl
  have wrap (i) (hi : i ∈ F) (j) (hj : j ∈ F) : Wraps L R i j ↔ Around (Q i) (Q j) := by
    rw [Wraps,← p _ hi,← p _ hj,← q _ hi,← q _ hj,ahead_row,ahead_row];rfl
  constructor
  · intro i hi j hj ne
    rw [← before _ hi _ hj,← before _ hj _ hi,← wrap _ hi _ hj,← wrap _ hj _ hi]
    exact v.order _ hi _ hj ne
  · exact fun _ hi _ hj e => v.different _ hi _ hj ((before _ hi _ hj).mpr e)
  intro i hi k hk j hj e d l r
  exact (wrap _ hk _ hj).mp (v.grouped _ hi _ hk _ hj e d ((wrap _ hi _ hk).mpr l)
    ((wrap _ hi _ hj).mpr r))
end CycleLengths.Arrangement
