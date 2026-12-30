import CycleLengths.Slices
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh
variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {P : Segment G n}
  {I : Finset (Slice n)}

def Threes (S A : Finset Edge) :=
  A ⊆ S ∧ Pack left right A ∧ ∀ x ∈ A, right x=left x+3

theorem nu_realized (S : Finset Edge) : ∃ A, Threes S A ∧ #A=nu S := by
  classical
  let B := S.powerset.filter fun A => Pack left right A ∧ ∀ x ∈ A, right x=left x+3
  have ne : B.Nonempty := ⟨∅,by simp [B,Pack]⟩
  obtain ⟨A,hA,eq⟩ := sup_mem_of_nonempty (f:=card) ne
  obtain ⟨g,h⟩ := mem_filter.mp hA
  exact ⟨A,⟨mem_powerset.mp g,h⟩,eq⟩

lemma Threes.bound {A S : Finset Edge} (h : Threes S A) : #A ≤ nu S := by
  classical
  exact le_sup (f:=card) (b:=A) (mem_filter.mpr ⟨mem_powerset.mpr h.1,h.2⟩)

lemma local_pack (P : Segment G n) (i : Slice n) :
    ∃ B, Threes P.chords B ∧ #B=P.localNu i ∧ ∀ x ∈ B, i.lo ≤ left x ∧ right x ≤ i.hi := by
  obtain ⟨A,⟨sub,p,d⟩,eq⟩ := nu_realized (P.cutPath i).chords
  let f := fun x => (i.lo+left x,i.lo+right x)
  have inj : Function.Injective f := fun _ _ e => Prod.ext
    (Nat.add_left_cancel (congrArg Prod.fst e)) (Nat.add_left_cancel (congrArg Prod.snd e))
  refine ⟨A.image f,⟨image_subset_iff.mpr (fun x h => (shifted_edge P i x (sub h)).1),?_,?_⟩,
    (card_image_of_injective _ inj).trans eq,?_⟩
  · intro a ha b hb ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (p x hx y hy (fun h => ne (congrArg f h))).imp
      (Nat.add_le_add_left · i.lo) (Nat.add_le_add_left · i.lo)
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    change i.lo+right x=i.lo+left x+3
    rw [d x hx,Nat.add_assoc]
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact ⟨Nat.le_add_right _ _,(shifted_edge P i x (sub hx)).2⟩

theorem nu_sum (P : Segment G n) (d : Ordered I Slice.lo Slice.hi) :
    ∑ i ∈ I, P.localNu i ≤ nu P.chords := by
  choose A p c b using local_pack P
  have ne (i) (hi : i ∈ I) (j) (hj : j ∈ I) (u : i ≠ j)
      (x) (hx : x ∈ A i) (y) (hy : y ∈ A j) : right x<left y ∨ right y<left x := by
    have := b i x hx
    have := b j y hy
    have := d i hi j hj u
    omega
  have dis : (I : Set (Slice n)).PairwiseDisjoint A := by
    intro i hi j hj u
    apply disjoint_left.mpr
    intro x hx hy
    have := ne i hi j hj u x hx x hy
    have := (p i).2.2 x hx
    omega
  have g : Threes P.chords (I.biUnion A) := by
    refine ⟨biUnion_subset_iff_forall_subset.mpr (fun i _ => (p i).1),?_,?_⟩
    · intro x hx y hy v
      obtain ⟨i,hi,xm⟩ := mem_biUnion.mp hx
      obtain ⟨j,hj,ym⟩ := mem_biUnion.mp hy
      by_cases e : i=j
      · subst j
        exact (p i).2.1 _ xm _ ym v
      exact (ne i hi j hj e _ xm _ ym).imp le_of_lt le_of_lt
    intro x hx
    obtain ⟨i,_,xm⟩ := mem_biUnion.mp hx
    exact (p i).2.2 _ xm
  have v := g.bound
  rwa [card_biUnion dis,sum_congr rfl (fun i _ => c i)] at v
end CycleLengths.Segment
