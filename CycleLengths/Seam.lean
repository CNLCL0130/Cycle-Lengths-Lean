import CycleLengths.Clamps
namespace CycleLengths.Arrangement
open Finset Mesh Shorten SimpleGraph
variable {X : Type*} {G : SimpleGraph X} {n x y a b c d e k g h i j : ℕ} {P : Segment G n}
    {L M A B C D E I J K N : List ℕ} {W U : Row}

def Touch (L : List ℕ) (x y : ℕ) := ¬ missingEdge x y L

lemma Touch.symm (h : Touch L x y) : Touch L y x := by
  unfold Touch missingEdge
  rw [edge_symm y x];exact h

lemma Touch.left (h : Touch A x y) (B) : Touch (A++B) x y :=
  fun m => h (List.chain'_append.mp m).1

lemma Touch.right (h : Touch B x y) (A) : Touch (A++B) x y :=
  fun m => h (List.chain'_append.mp m).2.1

lemma touch_seam (m : A.getLast?=some x) (k : B.head?=some y) : Touch (A++B) x y :=
  fun z => (List.chain'_append.mp z).2.2 x m y k rfl

lemma Touch.distance (h : Touch L x y) (v : L.Nodup) (a : x ∈ L) (b : y ∈ L) :
    apart (pos L x) (pos L y)=1 := by
  by_contra ne
  exact h ((miss_iff v a b).mpr ne)

structure Remains (W : Row) (L M : List ℕ) : Prop where
  keep : ∀ x ∈ L, x ∉ W → x ∈ M
  edges : ∀ x y, x ∉ W → y ∉ W → Touch L x y → Touch M x y

lemma Remains.intact (r : Remains W L M) (v : Intact n U L) (s : U ⊆ W)
    (m : L.Nodup) (z : M.Nodup) : Intact n W M := by
  have o (x) (h : x ∉ W) : x ∉ U := fun e => h (s e)
  have a (x) (h : x<n) (q : x ∉ W) := v.mem x h (o _ q)
  have b (x) (h : x<n) (q : x ∉ W) := r.keep _ (a _ h q) q
  refine ⟨b,?_⟩
  intro x h u t
  have l : x<n := by omega
  have f : Touch L x (x+1) := fun p =>
    (miss_iff m (a _ l u) (a _ h t)).mp p (v.step _ h (o _ u) (o _ t))
  exact (r.edges _ _ u t f).distance z (b _ l u) (b _ h t)

lemma miss_skip (p : missingEdge x y A) (q : missingEdge x y B)
    (ha : A.getLast?=some a) (hb : B.head?=some b)
    (s : Shorten.inside W I) (t : a ∈ W ∨ b ∈ W) (xw : x ∉ W) (yw : y ∉ W) :
    missingEdge x y (A++I++B) := by
  have no (u) (v) (l : u ∈ W ∨ v ∈ W) : edge u v ≠ edge x y := by
    intro e
    rcases edge_eq.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  rcases I with _|⟨i,I⟩
  · rw [List.append_nil]
    apply List.Chain'.append p q
    intro u hu v hv
    simp only [ha,hb,Option.mem_def,Option.some.injEq] at hu hv
    subst u v;exact no _ _ t
  have z : missingEdge x y (i::I) :=
    List.chain'_iff_get.mpr fun _ _ => no _ _ (.inl (s _ (List.get_mem _ _)))
  have both : missingEdge x y (A++(i::I)) := by
    apply List.Chain'.append p z
    intro _ _ u hu
    exact no _ _ (.inr (s _ (List.mem_of_mem_head? hu)))
  apply List.Chain'.append both q
  intro u hu v _
  have e : u ∈ (i::I).getLast? := by
    rw [List.getLast?_append] at hu
    cases l : (i::I).getLast? with
    | none => simp at l
    | some y => rw [l] at hu;exact hu
  exact no _ _ (.inl (s _ (List.mem_of_mem_getLast? e)))

structure Cut (W : Row) (L : List ℕ) (a b : ℕ) : Prop where
  first : a ∈ L
  last : b ∈ L
  lt : pos L a<pos L b
  hidden : Shorten.inside W (gapAt L a b)
  endpt : a ∈ W ∨ b ∈ W

lemma Cut.pocket (v : Run L U) (x : a ∈ U) (y : b ∈ U) (l : pos L a<pos L b)
    (s : pocket a b ⊆ W ∨ pocket b a ⊆ W) (z : L.Nodup) : Cut W L a b := by
  have ne : a ≠ b := fun e => l.ne (congrArg (pos L) e)
  refine ⟨v.mem _ x,v.mem _ y,l,?_,?_⟩
  · intro i hi
    obtain ⟨_,p,q⟩ := (gap_mem (v.mem _ y) z).mp hi
    have m := v.gap x y i hi
    have t := v.iso _ x _ y
    have h := v.iso _ x _ m
    have k := v.iso _ m _ y
    unfold apart at *
    rcases s with u|u <;> exact u (mem_pocket.mpr (by omega))
  rcases s with u|u
  · exact .inl (u (mem_pocket.mpr (by omega)))
  exact .inr (u (mem_pocket.mpr (by omega)))

lemma Reroute.permuted (v : Reroute P L) (p : L.Perm (M++I)) (s : Strip P 0 n M) :
    Reroute P M := by
  refine ⟨s,(List.nodup_append.mp (p.nodup_iff.mp v.simple)).1,?_⟩
  exact fun _ h => v.fit _ (p.mem_iff.mpr (List.mem_append.mpr (.inl h)))

lemma keep_of_perm (p : L.Perm (M++I)) (u : Shorten.inside W I) :
    ∀ x ∈ L, x ∉ W → x ∈ M := by
  intro x h t
  exact (List.mem_append.mp (p.mem_iff.mp h)).resolve_right (fun e => t (u _ e))
end CycleLengths.Arrangement
