import CycleLengths.SourcedRows
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}
variable {i j : Tile} {k u z : ℕ} {W B S N : Row} {I : Finset Row} {J K : Tile → Row}
variable {α : Type*} {Γ : SimpleGraph α} {P₀ : Segment Γ n} {Y₀ : Row}

variable {d : ℕ}

def Excluding (P : Segment Γ n) (Y : Row) (h j l g : ℕ) :=
  ∃ (A : Finset Tile) (I : Finset Row) (J K : Tile → Row),
    #I ≤ j ∧ #A ≤ l ∧ #(A.image Prod.fst) ≤ g ∧ LeavesZero A I J K ∧ Scheme P Y h I A J K Prod.fst

structure RegularData (n k r : ℕ) (T : Row) (f : ℕ → ℕ) (M : Row)
    (D : List ℕ) (W Y : Row) (E : LinksSet) (g : ℕ) : Prop where
  sub : Y ⊆ T
  mem : ∀ x ∈ Y, x ∈ D
  intact : Intact (n+1) W D
  free : Disjoint M W
  edges : E ⊆ arrowsE T f
  size : #E ≤ g*4
  route : Reroute (basePath n E) D
  scheme : ∀ {α : Type*} {Γ : SimpleGraph α} {P : Segment Γ n}, (r' : Reroute P D) →
    Wired P T f → Excluding r'.path (placed D Y) (2*capacity n k r) (44*k) (3*k) g
  trace : Traced D (arrowsE T f) (placed D Y) (2*capacity n k r) (44*k) (3*k) g

def expense (n d k r m g : ℕ) :=
  18*(n+1)+d*(m*(r+1))+d*(g*(2*(k.sqrt+1))*capacity n k r) +
    d*(g*(4*(unitWidth (4*(n+1)) k.sqrt+r))) +
    d*((43*k)*(2*(2*(n+1)/room k d+r)+1))+d*(2*(g*4))

lemma short_bound (d k n x : ℕ) (hd : 0<d) (u : room k d*x<2*(n+1)) :
    x ≤ 2*(n+1)/room k d := by
  have a : 0<room k d := by unfold room;positivity
  exact (Nat.le_div_iff_mul_le a).mpr ((Nat.mul_comm _ _).trans_le u.le)

lemma drop_union (T Z B Y S E : Row)  :
    #(T \ E) ≤ #(T \ (Z ∪ B))+#(Z \ Y)+#(B \ S)+#((Y ∪ S) \ E) := by
  have sub : T \ E ⊆ (T \ (Z ∪ B)) ∪ (Z \ Y) ∪ (B \ S) ∪ ((Y ∪ S) \ E) := by
    intro i hi
    simp only [mem_union,mem_sdiff] at hi ⊢
    tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))

lemma Clamp.nozero (z : Clamp T f t A L R U V O g P Q) (h : i ∈ A) (e : i.1=g) :
    0 ∉ L i ∧ 0 ∉ R i := by
  obtain ⟨l,r⟩ := z.center i h e
  exact ⟨fun m => Nat.not_lt_zero _ (l 0 m).1,fun m => Nat.not_lt_zero _ (r 0 m).1⟩

lemma pack_windows {p' q' : BoxName → Rail} (ar : Arrows (n+1) T f) (cap : ∀ x, #(heads T f {x}) ≤ r)
    (raw : Raw n w T f M Z C L R U V O) (sub : A ⊆ Z.image C)
    (p : 0<k) (s : B ⊆ T) (short : ∀ x ∈ B, highEnd T f x-lowEnd T f x ≤ u)
    (mask : W=held p' q' (A.image Prod.fst))
    (few : #A ≤ 3*k) (num : #(A.image Prod.fst) ≤ k) :
    ∃ S I, WindowsFor n (unitWidth (2*(n+1)) k) T f B W A L R S I ∧
      #I ≤ 44*k ∧ #(B \ S) ≤ Shorten.width T f W+(43*k)*(2*(u+r)+1) ∧
      ∀ X ∈ I, 0 ∉ X := by
  subst W
  obtain ⟨F,_,l,m⟩ := held_guard p' q' (A.image Prod.fst)
  obtain ⟨J,x,y⟩ := raw.patch_guard sub
  let D := insert 0 (F ∪ J)
  have size : k+2*#D ≤ 43*k := by
    have := card_insert_le 0 (F ∪ J)
    have := card_union_le F J
    unfold D;omega
  have u₁ : F ⊆ D := Subset.trans subset_union_left (subset_insert _ _)
  have u₂ : J ⊆ D := Subset.trans subset_union_right (subset_insert _ _)
  obtain ⟨S,I,a,j,k',z⟩ := fill_windows ar cap p s short (m.mark u₁)
    (fun _ h => (y _ h).mark u₂)
  exact ⟨S,I,a,by omega,k'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _),
    fun _ h e => disjoint_left.mp (z _ h) e (mem_insert_self _ _)⟩
end CycleLengths.Arrangement
