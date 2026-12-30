import CycleLengths.FillWindows
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}
variable {i j : Tile} {k u z : ℕ} {W B S N : Row} {I : Finset Row} {J K : Tile → Row}
variable {α : Type*} {Γ : SimpleGraph α} {P₀ : Segment Γ n} {Y₀ : Row}

def spare (S : Row) (f : ℕ → ℕ) (E : LinksSet) := S.filter fun i => arrow f i ∉ E

lemma spare_loss (S f E) : #(S \ spare S f E) ≤ 2*#E := by
  apply le_trans _ (endpoints E)
  apply card_le_card
  intro i h
  obtain ⟨m,k⟩ := mem_sdiff.mp h
  have a : arrow f i ∈ E := by
    by_contra l;exact k (mem_filter.mpr ⟨m,l⟩)
  exact mem_biUnion.mpr ⟨_,a,incident _ _⟩

def Skips (T : Row) (f : ℕ → ℕ) := ∀ x ∈ T, x+1<f x ∨ f x+1<x

lemma skipped_edge (v : Reroute (basePath n E) D) (skip : Skips T f)
    {x : ℕ} (h : x ∈ T) (o : arrow f x ∉ E) :
    missingEdge x (f x) D := by
  apply v.strip.links.imp
  intro i j z e
  change (chordGraph E).Adj i j at z
  rcases z.2 with l|l
  · have r := skip x h
    unfold apart at l
    rcases edge_eq.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  rw [e] at l;exact o l

lemma place_support (v : Reroute (basePath n E) D) (skip : Skips T f)
    (s : S ⊆ T) (y : ∀ x ∈ X, x ∈ D) (a : internal f S X)
    (r : Reroute P₀ D) (wire : Wired P₀ T f) :
    Supports r.path (placed D (spare S f E)) (placed D X) := by
  intro i hi he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨j,hj,e⟩ := mem_image.mp he
  have m := y x hx
  have eq : j=x := by
    by_cases q : j ∈ D
    · exact (List.idxOf_inj q m).mp e
    have l := e.trans_lt (pos_lt m)
    exact (q (List.idxOf_lt_length_iff.mp l)).elim
  subst j
  obtain ⟨u,k⟩ := mem_filter.mp hj
  have l := a x hx u
  have t := y _ l
  refine ⟨_,mem_image_of_mem (pos D) l,?_,?_⟩
  · have b := (miss_iff v.simple m t).mp (skipped_edge v skip (s u) k)
    have ne : pos D x ≠ pos D (f x) := by
      intro e
      have h := (List.idxOf_inj m t).mp e
      exact (wire _ (s u)).ne (congrArg P₀.v h)
    unfold apart at b;omega
  change Γ.Adj (P₀.v (entry D (pos D x))) (P₀.v (entry D (pos D (f x))))
  rw [read_pos m,read_pos t]
  exact wire x (s u)

lemma placed_dis (a : ∀ x ∈ X, x ∈ D) (b : ∀ y ∈ Y, y ∈ D) (z : Disjoint X Y) :
    Disjoint (placed D X) (placed D Y) := by
  apply disjoint_left.mpr
  intro i h m
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨y,hy,e⟩ := mem_image.mp m
  have eq := (List.idxOf_inj (b _ hy) (a _ hx)).mp e
  subst y;exact disjoint_left.mp z hx hy

lemma placed_nozero (r : Reroute P₀ D) (o : 0 ∉ X) : 0 ∉ placed D X := by
  intro h
  obtain ⟨x,hx,e⟩ := mem_image.mp h
  have lt := e.trans_lt r.strip.long
  have m : x ∈ D := List.idxOf_lt_length_iff.mp lt
  have eq : x=0 := (read_pos m).symm.trans ((congrArg (entry D) e).trans r.strip.start)
  subst x;exact o hx

lemma placed_count (h : ∀ x ∈ S, x ∈ D) : #(placed D S)=#S :=
  card_image_of_injOn fun _ u _ v => (List.idxOf_inj (h _ u) (h _ v)).mp

lemma placed_union (D X Y) : placed D (X ∪ Y)=placed D X ∪ placed D Y := image_union _ _

lemma Raw.connects (v : Raw n w T f M Z C L R U V O) (h : i ∈ Z.image C)
    (x : ∀ m ∈ L i, m ∈ D) (y : ∀ m ∈ R i, m ∈ D) (r : Reroute P₀ D) (wire : Wired P₀ T f) :
    ∃ u ∈ placed D (L i), ∃ b ∈ placed D (R i), Γ.Adj (r.path.v u) (r.path.v b) := by
  obtain ⟨a,b,s⟩ := v.represent
  have l := (s.left _ h).1
  have k := (s.right _ h).1
  refine ⟨_,mem_image_of_mem (pos D) l,_,mem_image_of_mem (pos D) k,?_⟩
  change Γ.Adj (P₀.v (entry D (pos D (a i)))) (P₀.v (entry D (pos D (b i))))
  rw [read_pos (x _ l),read_pos (y _ k)]
  obtain ⟨j,hj,e⟩ := s.link _ h
  rcases edge_eq.mp e with ⟨u,t⟩|⟨u,t⟩ <;> rw [u,t]
  · exact wire _ hj
  exact (wire _ hj).symm
end CycleLengths.Arrangement
