import CycleLengths.OrderLayers
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}

variable {I J : Tile → Row} {i j : Tile}

def fore (D : List ℕ) (p q : BoxName → Rail) (g : BoxName) := pos D (p g).b < pos D (q g).b
instance decFore (D p q g) : Decidable (fore D p q g) := by unfold fore;infer_instance

noncomputable def axisAt (D : List ℕ) (p q s b : BoxName → Rail) (g : BoxName) :=
  if fore D p q g then s g else b g
noncomputable def turn (D : List ℕ) (p q : BoxName → Rail) (L R : Tile → Row) (i : Tile) :=
  placed D (if fore D p q i.1 then L i else R i)

lemma Rig.canonical (v : Rig n t T f M G U V p q) (hg : g ∈ G) (a : Progress n G H p q D) :
    Facing p q g D (axisAt D p q p q g) (axisAt D p q q p g) := by
  obtain ⟨x,y,l⟩ := v.spines hg a.full
  unfold axisAt
  by_cases e : fore D p q g
  · rw [if_pos e,if_pos e];exact ⟨.inl ⟨rfl,rfl⟩,e⟩
  rw [if_neg e,if_neg e]
  exact ⟨.inr ⟨rfl,rfl⟩,(left_of x y l (p g).spine_b (q g).spine_b).resolve_left e⟩

lemma Rig.reflected (v : Rig n t T f M G U V p q) (a : Progress n G H p q D)
    (m : MaximalAt n G H p q) (hg : g ∈ G) : Opposed D (p g) (q g) := by
  obtain ⟨x,y,l⟩ := v.face hg a
  have o := v.opposite a m hg l
  rcases l.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact o
  exact o.swap

structure Reordered (D : List ℕ) (A : Finset Tile) (L R I J : Tile → Row) (B : Row) : Prop where
  nested : NestedRows A I J Prod.fst
  part : ∀ i ∈ A, Piece (D.length-1) (I i) ∧ Piece (D.length-1) (J i) ∧ Ahead (I i) (J i)
  choice : ∀ i ∈ A, (I i=placed D (L i) ∧ J i=placed D (R i)) ∨
    (I i=placed D (R i) ∧ J i=placed D (L i))
  free : ∀ i ∈ A, Disjoint (L i) B ∧ Disjoint (R i) B

lemma Rig.turn_rows (v : Rig n t T f M (A.image Prod.fst) U V p q)
    (a : Progress n (A.image Prod.fst) H p q D) (m : MaximalAt n (A.image Prod.fst) H p q)
    (raw : Raw n w T f M Z C L R U V O) (s : A ⊆ Z.image C)
    (c : ∀ g ∈ A.image Prod.fst, Clamp T f t A L R U V O g (p g) (q g)) :
    Reordered D A L R (turn D p q L R) (turn D p q R L) (held p q (A.image Prod.fst)) := by
  let G := A.image Prod.fst
  let X := sidesAt D (axisAt D p q p q)
  let Y := sidesAt D (axisAt D p q q p)
  let I := turn D p q L R
  let J := turn D p q R L
  have axes : Layers G X Y := v.layers a m (fun _ h => v.canonical h a)
  have mem (i) (hi : i ∈ A) : i.1 ∈ G := mem_image_of_mem _ hi
  have sub (i) (hi : i ∈ A) : L i ⊆ (p i.1).spine ∧ R i ⊆ (q i.1).spine := by
    obtain ⟨l,r⟩ := (c _ (mem _ hi)).center i hi rfl
    exact ⟨l.sub,r.sub⟩
  have fit (i) (hi : i ∈ A) : I i ⊆ X i.1 ∧ J i ⊆ Y i.1 := by
    obtain ⟨l,r⟩ := sub i hi
    simp only [I,J,X,Y,turn,sidesAt,axisAt]
    split
    · exact ⟨placed_sub D l,placed_sub D r⟩
    exact ⟨placed_sub D r,placed_sub D l⟩
  have pieces (i) (hi : i ∈ A) :
      Piece (D.length-1) (I i) ∧ Piece (D.length-1) (J i) ∧ Ahead (I i) (J i) := by
    obtain ⟨l,r⟩ := sub i hi
    obtain ⟨x,y,_⟩ := raw.pairs i (s hi)
    obtain ⟨u,k,_⟩ := v.spines (mem _ hi) a.full
    have t := placed_piece (sub_run u l x.solid) x.ne
    have b := placed_piece (sub_run k r y.solid) y.ne
    have ord := (v.faced (mem _ hi) a (v.canonical (mem _ hi) a)).2.2.1
    refine ⟨?_,?_,(placed_ahead ord).sub (fit _ hi).1 (fit _ hi).2⟩ <;>
      simp only [I,J,turn] <;> split <;> assumption
  refine ⟨nest_layers axes ?_ ?_,pieces,?_,?_⟩
  · intro i hi
    obtain ⟨x,y,b⟩ := pieces i hi
    exact ⟨x.ne,y.ne,b,fit i hi⟩
  · intro i hi j hj e ne
    have aux (i) (hi : i ∈ A) (j) (hj : j ∈ A) (e : i.1=j.1)
        (o : Ahead (L i) (L j) ∧ sideOrder (O i.1) (R i) (R j)) :
        Mirrored (I i) (I j) (J i) (J j) := by
      have h := mem _ hi
      obtain ⟨u,k,_⟩ := v.spines h a.full
      obtain ⟨x,y⟩ := (c _ h).order
      obtain ⟨l,r⟩ := sub i hi
      obtain ⟨l',r'⟩ := sub j hj
      rw [← e] at l' r'
      have z := clamped_order x y u k (v.reflected a m h) l l' r r' o.1 o.2
      simp only [I,J,turn,← e]
      split
      · exact z
      exact z.swap
    rcases raw.straight _ (s hi) _ (s hj) e ne with k|k
    · exact aux _ hi _ hj e k
    rw [e] at k
    exact (aux _ hj _ hi e.symm k).reverse
  · intro i _
    unfold turn;split <;> simp
  intro i hi
  obtain ⟨l,r⟩ := v.free (mem i hi)
  exact ⟨l.mono_left (sub i hi).1,r.mono_left (sub i hi).2⟩
end CycleLengths.Arrangement
