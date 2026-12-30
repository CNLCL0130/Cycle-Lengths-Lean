import CycleLengths.Neighbors
namespace CycleLengths.Shorten
open Finset Mesh
variable {n w a d e k g h : ℕ} {T M U W X Y Z : Row} {f : ℕ → ℕ} {L I : List ℕ} {r : Phase}

lemma Guard.mark (v : Guard M U) (s : M ⊆ W) : Guard W U :=
  fun _ t p => v _ t (p.mono_right s)

lemma Guard.union {V : Row} (p : Guard M U) (q : Guard W V) : Guard (M ∪ W) (U ∪ V) := by
  intro B t h i hi ne
  have a := p _ t (h.mono_right subset_union_left) i hi (fun e => ne (mem_union_left _ e))
  have b := q _ t (h.mono_right subset_union_right) i hi (fun e => ne (mem_union_right _ e))
  exact disjoint_union_right.mpr ⟨a,b⟩

lemma guard_empty (M : Row) : Guard M ∅ := fun _ _ _ _ _ _ => disjoint_empty_right _

lemma Solid.guard (s : Solid X) : ∃ M ⊆ X, #M ≤ 2 ∧ Guard M X := by
  rcases X.eq_empty_or_nonempty with e|ne
  · subst X;exact ⟨∅,Subset.refl _,by simp,guard_empty _⟩
  let a := X.min' ne
  let b := X.max' ne
  have l : a ∈ X := X.min'_mem ne
  have u : b ∈ X := X.max'_mem ne
  refine ⟨{a,b},insert_subset l (singleton_subset_iff.mpr u),card_le_two,?_⟩
  intro B t dis i hi out
  apply disjoint_left.mpr
  intro j hj y
  have x : a ≤ j := X.min'_le _ y
  have z : j ≤ b := X.le_max' _ y
  rcases lt_or_ge i a with p|p
  · exact disjoint_left.mp dis (t _ hi _ hj (mem_Icc.mpr ⟨p.le,x⟩)) (by simp)
  rcases lt_or_ge b i with q|q
  · exact disjoint_left.mp dis (t _ hj _ hi (mem_Icc.mpr ⟨z,q.le⟩)) (by simp)
  exact out (s _ l _ u (mem_Icc.mpr ⟨p,q⟩))

lemma Rooms.guard (h : Rooms n w T f M U X Y Z) (s : Guard M U) :
    ∃ N, M ⊆ N ∧ #N ≤ #M+6 ∧ Guard N (U ∪ X ∪ Y ∪ Z) := by
  obtain ⟨A,_,a,u⟩ := h.x.solid.guard
  obtain ⟨B,_,b,v⟩ := h.y.solid.guard
  obtain ⟨C,_,c,t⟩ := h.z.solid.guard
  have := card_union_le M A
  have := card_union_le (M ∪ A) B
  have := card_union_le (M ∪ A ∪ B) C
  exact ⟨_,fun _ h => mem_union_left _ (mem_union_left _ (mem_union_left _ h)),
    by omega,((s.union u).union v).union t⟩

lemma Rooms.width_bound (v : Rooms n w T f M U X Y Z) :
    width T f (U ∪ X ∪ Y ∪ Z) ≤ width T f U + 3*w := by
  have := v.x.size
  have := v.y.size
  have := v.z.size
  have := width_union T f U X
  have := width_union T f (U ∪ X) Y
  have := width_union T f (U ∪ X ∪ Y) Z
  omega

lemma Rooms.free (v : Rooms n w T f M U X Y Z) {K : Row} (s : K ⊆ M)
    (k : Disjoint K U) : Disjoint K (U ∪ X ∪ Y ∪ Z) := by
  simp only [disjoint_union_right]
  exact ⟨⟨⟨k,v.x.free.symm.mono_left s⟩,v.y.free.symm.mono_left s⟩,v.z.free.symm.mono_left s⟩

lemma inOrder.live (l : inOrder L X a d) (v : Run L X) :
    a ∈ L ∧ d ∈ L ∧ pos L a<pos L d := ⟨v.mem _ l.1,v.mem _ l.2.1,l.2.2⟩

lemma InPhase.line (order : InPhase L X Y Z r) (x : inOrder L X a d) (y : inOrder L Y e k)
    (z : inOrder L Z g h) (v : Run L X) (s : Run L Y) (t : Run L Z) :
    InLine L (ports r a d e k g h) := by
  obtain ⟨a₀,d₀,i⟩ := x.live v
  obtain ⟨e₀,k₀,j⟩ := y.live s
  obtain ⟨g₀,h₀,l⟩ := z.live t
  cases r with
  | xyz => exact ⟨a₀,d₀,e₀,k₀,g₀,h₀,i,order.1 _ x.2.1 _ y.1,j,order.2 _ y.2.1 _ z.1,l⟩
  | yzx => exact ⟨e₀,k₀,g₀,h₀,a₀,d₀,j,order.1 _ y.2.1 _ z.1,l,order.2 _ z.2.1 _ x.1,i⟩
  | zxy => exact ⟨g₀,h₀,a₀,d₀,e₀,k₀,l,order.1 _ z.2.1 _ x.1,i,order.2 _ x.2.1 _ y.1,j⟩

def AllGaps (U W : Row) (L : List ℕ) (l : Ports) :=
  Exposed U l (gapAt L l.a l.d) (gapAt L l.e l.f) (gapAt L l.g l.h) ∧
  Concealed W l (gapAt L l.a l.d) (gapAt L l.e l.f) (gapAt L l.g l.h)

lemma Rooms.gaps (v : Rooms n w T f M U X Y Z) (t : Intact n U L) (r : Phase)
    (x : inOrder L X a d) (y : inOrder L Y e k) (z : inOrder L Z g h) :
    AllGaps U (U ∪ X ∪ Y ∪ Z) L (ports r a d e k g h) := by
  have separate {B : Row} {K : List ℕ} (u : Disjoint B U) (s : B ⊆ U ∪ X ∪ Y ∪ Z) (j : inside B K) :
      outside U K ∧ inside (U ∪ X ∪ Y ∪ Z) K :=
    ⟨fun _ l => disjoint_left.mp u (j _ l),fun _ l => s (j _ l)⟩
  obtain ⟨m,n⟩ := separate v.x.fresh (by intro i hi;simp [hi]) ((v.x.run t).closed x.1 x.2.1)
  obtain ⟨o,p⟩ := separate v.y.fresh (by intro i hi;simp [hi]) ((v.y.run t).closed y.1 y.2.1)
  obtain ⟨q,u⟩ := separate v.z.fresh (by intro i hi;simp [hi]) ((v.z.run t).closed z.1 z.2.1)
  cases r
  · exact ⟨⟨m,o,q⟩,n,p,u⟩
  · exact ⟨⟨o,q,m⟩,p,u,n⟩
  exact ⟨⟨q,m,o⟩,u,n,p⟩
end CycleLengths.Shorten
