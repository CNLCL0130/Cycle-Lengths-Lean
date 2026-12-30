import CycleLengths.Weave
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}

def Rail.extent (P : Rail) := segment P.a P.d
lemma Rail.full (P : Rail) (h : P.valid) : P.sits P.extent := by
  simp only [Rail.sits,Rail.extent,mem_segment]
  simp only [Rail.valid,Rail.ordered,Rail.rev] at h
  omega
lemma Rail.ext_sub (h : P.sits X) (s : Solid X) : P.extent ⊆ X :=
  segment_sub s h.1 h.2.2.2
lemma Rail.rev_ext (P : Rail) : P.rev.extent=P.extent := by
  simp [Rail.extent,Rail.rev,segment,min_comm,max_comm]

def reserves (P Q : Rail) := P.cuts ∪ Q.cuts
def held (p q : BoxName → Rail) (G : Finset BoxName) := G.biUnion fun g => reserves (p g) (q g)
def ties (P Q : Rail) : LinksSet :=
  {edge P.a Q.a,edge P.b Q.b,edge P.c Q.c,edge P.d Q.d}
def wiring (p q : BoxName → Rail) (G : Finset BoxName) := G.biUnion fun g => ties (p g) (q g)
def Bond (D : List ℕ) (P Q : Rail) := Touch D P.b Q.b ∨ Touch D P.c Q.c

structure Rig (n t : ℕ) (T : Row) (f : ℕ → ℕ) (M : Row) (G : Finset BoxName)
    (U V : BoxName → Row) (p q : BoxName → Rail) : Prop where
  sides : Sides n M G U V
  sits : ∀ g ∈ G, (p g).sits (U g) ∧ (q g).sits (V g)
  valid : ∀ g ∈ G, (p g).valid ∧ (q g).valid
  small : ∀ g ∈ G, (p g).short T f t ∧ (q g).short T f t
  joins : ∀ g ∈ G, Joined T f (p g) (q g)

lemma Raw.rig (v : Raw n w T f M Z C L R U V O) (s : A ⊆ Z.image C)
    (c : ∀ g ∈ A.image Prod.fst, Clamp T f t A L R U V O g (p g) (q g)) :
    Rig n t T f M (A.image Prod.fst) U V p q := by
  have a := image_subset_image (f:=Prod.fst) s
  rw [image_image] at a
  exact ⟨⟨fun _ h => v.sides.pieces _ (a h),
    fun _ h _ k => v.sides.separate _ (a h) _ (a k)⟩,fun _ h => (c _ h).sits,
    fun _ h => (c _ h).valid,fun _ h => (c _ h).small,fun _ h => (c _ h).links⟩

lemma in_held (p q : BoxName → Rail) (hg : g ∈ H) : reserves (p g) (q g) ⊆ held p q H :=
  fun _ h => mem_biUnion.mpr ⟨_,hg,h⟩

lemma held_mono (p q : BoxName → Rail) (s : H ⊆ G) : held p q H ⊆ held p q G := by
  intro i hi
  obtain ⟨_,h,z⟩ := mem_biUnion.mp hi
  exact in_held p q (s h) z

lemma held_guard (p q : BoxName → Rail) (G : Finset BoxName) :
    ∃ A ⊆ held p q G, #A ≤ 8*#G ∧ Guard A (held p q G) := by
  induction G using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp,by simp only [held,biUnion_empty];exact guard_empty _⟩
  | @insert g G hg ih =>
    obtain ⟨A,x,l,u⟩ := (p g).cuts_guard
    obtain ⟨B,y,m,v⟩ := (q g).cuts_guard
    obtain ⟨C,z,o,k⟩ := ih
    rw [held,biUnion_insert,card_insert_of_not_mem hg]
    have := card_union_le A B
    have := card_union_le (A ∪ B) C
    exact ⟨_,union_subset_union (union_subset_union x y) z,by omega,(u.union v).union k⟩

lemma Rig.cost (v : Rig n t T f M G U V p q) (cap : ∀ x, #(heads T f {x}) ≤ r) :
    Shorten.width T f (held p q G) ≤ #G*(4*(t+r)) := by
  suffices ∀ H ⊆ G, Shorten.width T f (held p q H) ≤ #H*(4*(t+r)) from this G (Subset.refl _)
  intro H
  induction H using Finset.induction_on with
  | empty => simp [held,Shorten.width,heads]
  | @insert g H hg ih =>
    intro s
    obtain ⟨a,b⟩ := v.small _ (s (mem_insert_self _ _))
    have x := a.width cap
    have y := b.width cap
    have z := ih (Subset.trans (subset_insert _ _) s)
    have u := width_union T f (p g).cuts (q g).cuts
    rw [held,biUnion_insert,card_insert_of_not_mem hg,Nat.succ_mul]
    apply (width_union _ _ _ _).trans
    unfold held at z
    unfold reserves at z ⊢
    omega

lemma wiring_size (p q : BoxName → Rail) (G : Finset BoxName) : #(wiring p q G) ≤ #G*4 := by
  apply card_biUnion_le_card_mul
  intro g _
  unfold ties
  apply (card_insert_le _ _).trans
  exact Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two))

lemma Rig.wire (v : Rig n t T f M G U V p q) : wiring p q G ⊆ arrowsE T f := by
  intro i hi
  obtain ⟨g,hg,a⟩ := mem_biUnion.mp hi
  have hit {x y} (h : UsesArrow T f x y) : edge x y ∈ arrowsE T f := by
    obtain ⟨j,hj,m⟩ := h
    exact mem_image.mpr ⟨j,hj,m.symm⟩
  obtain ⟨l,m,o,k⟩ := v.joins _ hg
  simp only [ties,mem_insert,mem_singleton] at a
  rcases a with rfl|rfl|rfl|rfl
  · exact hit l
  · exact hit m
  · exact hit o
  exact hit k
end CycleLengths.Arrangement
