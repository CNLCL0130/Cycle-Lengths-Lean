import CycleLengths.TraceEdges
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}
variable {i j : Tile} {k u z : ℕ} {W B S N : Row} {I : Finset Row} {J K : Tile → Row}
variable {α : Type*} {Γ : SimpleGraph α} {P₀ : Segment Γ n} {Y₀ : Row}

structure Drawn (D : List ℕ) (E : LinksSet) (Y : Row) (h : ℕ) (I : Finset Row)
    (A : Finset Tile) (J K : Tile → Row) : Prop where
  nested : NestedRows A J K Prod.fst
  pair : ∀ i ∈ A, Piece (D.length-1) (J i) ∧ Piece (D.length-1) (K i) ∧ Ahead (J i) (K i) ∧
    #(J i)+#(K i) ≤ h
  single : ∀ x ∈ I, Piece (D.length-1) x ∧ #x ≤ h
  unique : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint x y
  separate : ∀ i ∈ A, ∀ x ∈ I, Disjoint x (J i) ∧ Disjoint x (K i)
  cover : ∀ x ∈ Y, (∃ t ∈ I, x ∈ t) ∨ ∃ i ∈ A, x ∈ J i ∪ K i
  supplied : Supplied D E Y I A J K

def Traced (D : List ℕ) (E : LinksSet) (Y : Row) (h j l g : ℕ) :=
  ∃ (A : Finset Tile) (I : Finset Row) (J K : Tile → Row),
    #I ≤ j ∧ #A ≤ l ∧ #(A.image Prod.fst) ≤ g ∧ LeavesZero A I J K ∧ Drawn D E Y h I A J K

lemma Scheme.draw {Q : Segment Γ (D.length-1)} (s : Scheme Q Y w I A J K Prod.fst)
    (g : Supplied D E Y I A J K) : Drawn D E Y w I A J K := by
  refine ⟨s.nested,?_,?_,s.unique,s.separate,s.cover,g⟩
  · intro i h
    obtain ⟨a,b,c,d,_⟩ := s.pair i h
    exact ⟨a,b,c,d⟩
  exact fun _ h => ⟨(s.single _ h).1,(s.single _ h).2.1⟩

lemma supply_rows (v : Raw n w T f M Z C L R U V O) (s : A ⊆ Z.image C)
    (y : WindowsFor n u T f B (held p q (A.image Prod.fst)) A L R S I)
    (b : Reordered D A L R J K (held p q (A.image Prod.fst)))
    (k : Intact (n+1) (held p q (A.image Prod.fst)) D)
    (g : Reroute (basePath n (wiring p q (A.image Prod.fst))) D) (skip : Skips T f)
    (c : ∀ g ∈ A.image Prod.fst, Clamp T f t A L R U V O g (p g) (q g)) :
    let E := wiring p q (A.image Prod.fst)
    let Y := longKept Z C A ∪ S
    Supplied D (arrowsE T f) (placed D (spare Y f E)) (I.image (placed D)) A J K := by
  obtain ⟨_,pc,sc,sub⟩ := WindowsFor.account v s y
  constructor
  · intro x hx
    obtain ⟨l,m,rfl⟩ := mem_image.mp hx
    obtain ⟨a,_,e,_⟩ := y.part _ m
    exact original_inside g skip sub (Intact.live_in k a e) (sc _ m)
  intro i hi
  obtain ⟨l,m,_⟩ := v.pairs _ (s hi)
  obtain ⟨p',q'⟩ := b.free _ hi
  have f₁ := Intact.live_in k l p'
  have f₂ := Intact.live_in k m q'
  constructor
  · rw [show J i ∪ K i=placed D (patch L R i) from b.patch hi]
    exact original_inside g skip sub (fun _ h => (mem_union.mp h).elim (f₁ _) (f₂ _)) (pc _ hi)
  obtain ⟨x,z,r⟩ := v.represent
  have h₁ := (r.left i (s hi)).1
  have h₂ := (r.right i (s hi)).1
  have a : i.1 ∈ A.image Prod.fst := mem_image_of_mem _ hi
  have u := (v.rig s c).free_link a ((c _ a).center _ hi rfl).1 h₁ (y:=z i)
  have e := original_pos g skip (f₁ _ h₁) (f₂ _ h₂) (r.link _ (s hi)) u
  rcases b.choice _ hi with ⟨r₁,r₂⟩|⟨r₁,r₂⟩ <;> rw [r₁,r₂]
  · exact ⟨_,mem_image_of_mem _ h₁,_,mem_image_of_mem _ h₂,e⟩
  exact ⟨_,mem_image_of_mem _ h₂,_,mem_image_of_mem _ h₁,e.symm⟩
end CycleLengths.Arrangement
