import CycleLengths.Rails
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}

def Joined (T : Row) (f : ℕ → ℕ) (P Q : Rail) :=
  UsesArrow T f P.a Q.a ∧ UsesArrow T f P.b Q.b ∧
  UsesArrow T f P.c Q.c ∧ UsesArrow T f P.d Q.d

def Rail.inside (P : Rail) (X : Row) :=
  ∀ i ∈ X, min P.b P.c < i ∧ i < max P.b P.c

lemma Rail.inside.sub {X : Row} (u : P.inside X) : X ⊆ P.spine :=
  fun i h => mem_segment.mpr ⟨(u i h).1.le,(u i h).2.le⟩

structure Clamp (T : Row) (f : ℕ → ℕ) (t : ℕ) (A : Finset Tile)
    (L R : Tile → Row) (U V : BoxName → Row) (O : BoxName → Bool) (g : BoxName)
    (P Q : Rail) : Prop where
  sits : P.sits (U g) ∧ Q.sits (V g)
  order : P.ordered ∧ (if O g then Q.ordered else Q.rev.ordered)
  small : P.short T f t ∧ Q.short T f t
  links : Joined T f P Q
  center : ∀ i ∈ A, i.1=g → P.inside (L i) ∧ Q.inside (R i)

lemma Clamp.valid (v : Clamp T f t A L R U V O g P Q) : P.valid ∧ Q.valid := by
  have z := v.order.2
  exact ⟨Or.inl v.order.1,by split at z;exact Or.inl z;exact Or.inr z⟩

lemma Chosen.clamp (v : Raw n w T f M Z C L R U V O)
    (u : Representatives n T f (Z.image C) L R O x y)
    (s : A ⊆ Z.image C) (z : Chosen T f t (Z.image C) A x y g a b c d) :
    ∃ P Q, Clamp T f t A L R U V O g P Q := by
  have all (i) (hi : i ∈ bundleOf (Z.image C) g) :
      x i ∈ U g ∧ y i ∈ V g ∧ UsesArrow T f (x i) (y i) := by
    obtain ⟨h,e⟩ := mem_filter.mp hi
    rw [← e]
    exact ⟨(v.pairs _ h).2.2.1 (u.left _ h).1,
      (v.pairs _ h).2.2.2.1 (u.right _ h).1,u.link _ h⟩
  have ord (i) (hi : i ∈ bundleOf (Z.image C) g) (j) (hj : j ∈ bundleOf (Z.image C) g)
      (l : x i<x j) : earlier (O g) (y i) (y j) := by
    obtain ⟨h,e⟩ := mem_filter.mp hi
    obtain ⟨k,p⟩ := mem_filter.mp hj
    rw [← e]
    exact u.yorder h k (e.trans p.symm) l
  obtain ⟨la,ra,sa⟩ := all _ z.first
  obtain ⟨lb,rb,sb⟩ := all _ z.second
  obtain ⟨lc,rc,sc⟩ := all _ z.third
  obtain ⟨ld,rd,sd⟩ := all _ z.last
  refine ⟨⟨x a,x b,x c,x d⟩,⟨y a,y b,y c,y d⟩,⟨⟨la,lb,lc,ld⟩,ra,rb,rc,rd⟩,
    ⟨⟨z.early.1,z.middle,z.late.1⟩,?_⟩,?_,⟨sa,sb,sc,sd⟩,?_⟩
  · have p := ord _ z.first _ z.second z.early.1
    have m := ord _ z.second _ z.third z.middle
    have q := ord _ z.third _ z.last z.late.1
    cases e : O g <;> simp [Rail.ordered,Rail.rev,earlier,e] at p m q ⊢ <;> tauto
  · have l := z.early.2
    have k := z.late.2
    simp only [Rail.short]
    omega
  intro i hi e
  obtain ⟨hb,eb⟩ := mem_filter.mp z.second
  obtain ⟨hc,ec⟩ := mem_filter.mp z.third
  obtain ⟨l,m⟩ := z.core i hi e
  obtain ⟨ll,lr⟩ := u.order _ hb _ (s hi) (eb.trans e.symm) l
  obtain ⟨rl,rr⟩ := u.order _ (s hi) _ hc (e.trans ec.symm) m
  constructor
  · intro j hj
    have := ll _ (u.left _ hb).1 _ hj
    have := rl _ hj _ (u.left _ hc).1
    dsimp;omega
  intro j hj
  have i₁ := (u.right _ hb).1
  have i₂ := (u.right _ hc).1
  dsimp
  rw [eb] at lr
  rw [e] at rr
  cases o : O g <;> simp [sideOrder,o] at lr rr
  · have := lr _ hj _ i₁
    have := rr _ i₂ _ hj
    omega
  have := lr _ i₁ _ hj
  have := rr _ hj _ i₂
  omega

theorem Raw.clamps (v : Raw n w T f M Z C L R U V O)
    (ar : Arrows (n+1) T f) (tp : 0<t) :
    ∃ A ⊆ Z.image C, #((Z.image C) \ A) ≤ #(families Z C)*(2*(t+1)) ∧
      ∃ p q : BoxName → Rail, ∀ g ∈ A.image Prod.fst, Clamp T f (unitWidth (4*(n+1)) t) A L R U V O g (p g) (q g) := by
  obtain ⟨x,y,u⟩ := v.represent
  obtain ⟨A,s,l,z⟩ := u.core ar tp
  rw [image_image] at l
  refine ⟨A,s,l,?_⟩
  have aux (g) (h : g ∈ A.image Prod.fst) : ∃ P Q, Clamp T f (unitWidth (4*(n+1)) t) A L R U V O g P Q := by
    obtain ⟨a,b,c,d,m⟩ := z g h
    exact m.clamp v u s
  choose! p q h using aux
  exact ⟨p,q,h⟩
end CycleLengths.Arrangement
