import CycleLengths.Locked
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}

variable {I J : Tile → Row} {S B : Rail}

def Layers (G : Finset BoxName) (U V : BoxName → Row) :=
  ∀ g ∈ G, ∀ h ∈ G, g ≠ h →
    Ahead (V g) (U h) ∨ Ahead (V h) (U g) ∨ Wraps U V g h ∨ Wraps U V h g

lemma Ahead.no_back (l : Ahead X Y) (r : Ahead Y X) (x : X.Nonempty) (y : Y.Nonempty) : False := by
  obtain ⟨i,m⟩ := x
  obtain ⟨j,n⟩ := y
  exact (l _ m _ n).asymm (r _ n _ m)

lemma nest_layers (outer : Layers (A.image Prod.fst) U V)
    (part : ∀ i ∈ A, (I i).Nonempty ∧ (J i).Nonempty ∧ Ahead (I i) (J i) ∧
      I i ⊆ U i.1 ∧ J i ⊆ V i.1)
    (same : ∀ i ∈ A, ∀ j ∈ A, i.1=j.1 → i ≠ j → Wraps I J i j ∨ Wraps I J j i) :
    NestedRows A I J Prod.fst := by
  have pair (i) (hi : i ∈ A) (j) (hj : j ∈ A) (ne : i.1 ≠ j.1) :=
    outer _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) ne
  have sub (i) (hi : i ∈ A) (j) (hj : j ∈ A) (w : Wraps U V i.1 j.1) : Wraps I J i j :=
    ⟨w.1.sub (part _ hi).2.2.2.1 (part _ hj).2.2.2.1,w.2.sub (part _ hj).2.2.2.2 (part _ hi).2.2.2.2⟩
  have endp (i) (hi : i ∈ A) (j) (hj : j ∈ A) (l : Ahead (V i.1) (U j.1)) : Ahead (J i) (I j) :=
    l.sub (part _ hi).2.2.2.2 (part _ hj).2.2.2.1
  constructor
  · intro i hi j hj d
    by_cases eq : i.1=j.1
    · exact .inr (.inr (same i hi j hj eq d))
    rcases pair i hi j hj eq with l|l|l|l
    · exact .inl (endp i hi j hj l)
    · exact .inr (.inl (endp j hj i hi l))
    · exact .inr (.inr (.inl (sub i hi j hj l)))
    exact .inr (.inr (.inr (sub j hj i hi l)))
  · intro i hi j hj l eq
    obtain ⟨a,b,c,_⟩ := part i hi
    obtain ⟨x,y,z,_⟩ := part j hj
    by_cases e : i=j
    · subst j;exact c.no_back l a b
    rcases same i hi j hj eq e with w|w
    · exact (z.trans w.2 y).no_back l x b
    exact (w.1.trans c a).no_back l x b
  intro i hi k hk j hj eq ne _ w
  obtain ⟨a,b,c,_⟩ := part i hi
  obtain ⟨x,y,z,_⟩ := part j hj
  rcases pair i hi j hj ne with l|l|l|l
  · exact ((z.trans w.2 y).no_back (endp _ hi _ hj l) x b).elim
  · exact ((w.1.trans z x).no_back (endp _ hj _ hi l) a y).elim
  · exact sub _ hk _ hj (eq ▸ l)
  exact (w.1.no_back (sub _ hj _ hi l).1 a x).elim

def placed (D : List ℕ) (X : Row) := X.image (pos D)

lemma placed_sub (D) (s : X ⊆ Y) : placed D X ⊆ placed D Y := image_subset_image s

lemma placed_ahead (z : FirstIn D X Y) : Ahead (placed D X) (placed D Y) := by
  intro i hi j hj
  obtain ⟨_,u,rfl⟩ := mem_image.mp hi
  obtain ⟨_,v,rfl⟩ := mem_image.mp hj
  exact z _ u _ v

lemma placed_piece (x : Run D X) (m : X.Nonempty) : Piece (D.length-1) (placed D X) := by
  refine ⟨m.image _,?_,?_⟩
  · intro i hi j hj z hz
    obtain ⟨_,u,rfl⟩ := mem_image.mp hi
    obtain ⟨_,v,rfl⟩ := mem_image.mp hj
    obtain ⟨s,e⟩ := x.between u v (mem_Icc.mp hz).1 (mem_Icc.mp hz).2
    exact mem_image.mpr ⟨_,s,e⟩
  intro i hi
  obtain ⟨_,u,rfl⟩ := mem_image.mp hi
  have := pos_lt (x.mem _ u)
  exact mem_range.mpr (by omega)

lemma placed_order (d : Disjoint P.spine Q.spine) (u : Run D P.spine) (v : Run D Q.spine)
    (l : pos D P.b<pos D Q.b) : Ahead (placed D P.spine) (placed D Q.spine) :=
  placed_ahead (u.order v d P.spine_b Q.spine_b l)
end CycleLengths.Arrangement
