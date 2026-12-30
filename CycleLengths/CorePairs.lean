import CycleLengths.Representatives
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b : Tile} {o : Bool} {g : BoxName}

def closeAt (T : Row) (f : ℕ → ℕ) (w : ℕ) (x y : Tile → ℕ) (a b : Tile) :=
  x a<x b ∧ apart (location T f (x a)) (location T f (x b)) +
    apart (location T f (y a)) (location T f (y b)) < w

structure Chosen (T : Row) (f : ℕ → ℕ) (w : ℕ) (F A : Finset Tile) (x y : Tile → ℕ)
    (g : BoxName) (a b c d : Tile) : Prop where
  first : a ∈ bundleOf F g
  second : b ∈ bundleOf F g
  third : c ∈ bundleOf F g
  last : d ∈ bundleOf F g
  early : closeAt T f w x y a b
  late : closeAt T f w x y c d
  middle : x b<x c
  core : ∀ i ∈ A, i.1=g → x b<x i ∧ x i<x c

lemma Representatives.trim (v : Representatives n T f F L R O x y)
    (ar : Arrows (n+1) T f) (tp : 0<t) (g : BoxName) :
    ∃ I ⊆ bundleOf F g, #I ≤ 2*(t+1) ∧
      (((bundleOf F g) \ I).Nonempty →
        ∃ a b c d, Chosen T f (unitWidth (4*(n+1)) t) F ((bundleOf F g) \ I) x y g a b c d) := by
  by_cases h : #(bundleOf F g) ≤ 2*(t+1)
  · exact ⟨_,Subset.refl _,h,by simp⟩
  obtain ⟨A,s,B,m,ac,bc,l,u,q⟩ := end_sets (v.inj g) (lt_of_not_ge h)
  obtain ⟨a,ha,b,hb,p⟩ := v.close ar s (show t < #A by omega) tp
  obtain ⟨c,hc,d,hd,r⟩ := v.close ar m (show t < #B by omega) tp
  have := card_union_le A B
  exact ⟨A ∪ B,union_subset s m,by omega,fun _ =>
    ⟨a,b,c,d,s ha,s hb,m hc,m hd,p,r,q _ hb _ hc,fun _ e _ => ⟨l _ hb _ e,u _ e _ hc⟩⟩⟩

theorem Representatives.core (v : Representatives n T f F L R O x y)
    (ar : Arrows (n+1) T f) (tp : 0<t) :
    ∃ A ⊆ F, #(F \ A) ≤ #(F.image Prod.fst)*(2*(t+1)) ∧ ∀ g ∈ A.image Prod.fst,
      ∃ a b c d, Chosen T f (unitWidth (4*(n+1)) t) F A x y g a b c d := by
  choose I _ size found using v.trim ar tp
  let D := (F.image Prod.fst).biUnion I
  let A := F \ D
  have bound : #D ≤ #(F.image Prod.fst)*(2*(t+1)) :=
    card_biUnion_le_card_mul _ _ _ (fun _ _ => size _)
  refine ⟨A,sdiff_subset,(remove_cost _ _).trans bound,?_⟩
  intro g hg
  have s (i) (hi : i ∈ A) (e : i.1=g) : i ∈ (bundleOf F g) \ I g := by
    obtain ⟨p,q⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨p,e⟩,fun z =>
      q (mem_biUnion.mpr ⟨g,mem_image.mpr ⟨i,p,e⟩,z⟩)⟩
  obtain ⟨i,hi,e⟩ := mem_image.mp hg
  obtain ⟨a,b,c,d,z⟩ := found g ⟨i,s i hi e⟩
  exact ⟨a,b,c,d,z.first,z.second,z.third,z.last,z.early,z.late,z.middle,
    fun _ h m => z.core _ (s _ h m) m⟩

lemma Raw.lost (v : Raw n w T f M Z C L R U V O) (_sub : A ⊆ Z.image C) :
    #(Z \ (Z.filter fun i => C i ∈ A)) ≤ #((Z.image C) \ A)*w := by
  let H := (Z.image C) \ A
  let B := fun i => hits T f (L i)
  have size (i) (hi : i ∈ H) : #(B i) ≤ w :=
    (hits_width _ _ _).trans (v.pairs i (mem_sdiff.mp hi).1).2.2.2.2.1
  have z : Z \ (Z.filter fun i => C i ∈ A) ⊆ H.biUnion B := by
    intro i hi
    obtain ⟨u,t⟩ := mem_sdiff.mp hi
    have h : C i ∈ H := mem_sdiff.mpr ⟨mem_image_of_mem _ u,fun e => t (mem_filter.mpr ⟨u,e⟩)⟩
    refine mem_biUnion.mpr ⟨C i,h,hits_iff.mpr ⟨v.sub u,?_⟩⟩
    have a := (v.occupied _ u).1
    rcases site_cases T f (i,false) with ⟨p,_⟩|⟨p,_⟩
    · unfold lowSite at a;rw [p] at a;exact .inl a
    unfold lowSite at a;rw [p] at a;exact .inr a
  exact (card_le_card z).trans (card_biUnion_le_card_mul _ _ _ size)
end CycleLengths.Arrangement
