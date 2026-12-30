import CycleLengths.Ribbon
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n a b c d e f g h i j k l x y z N : ℕ}
  {P : Segment G n} {L : List ℕ} {p q : Bool} {S : Row} {U : ℕ → ℕ → Prop}

noncomputable def costsAt (P : Segment G n) (p q : Bool) (e f g h : ℕ) (L : List ℕ) : Row := by
  classical
  exact (range (L.length+1)).filter (Obtainable P p q e f g h L)

lemma costsAt_iff : i ∈ costsAt P p q e f g h L ↔ Obtainable P p q e f g h L i := by
  classical
  rw [costsAt,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨M,_,u⟩
  rw [mem_range];omega

namespace Ribbon
variable {R : Ribbon P x y z}

def Table (R : Ribbon P x y z) (N : ℕ) (S : Row) :=
  ∀ l, 3 ≤ l → R.Path l → ∃ s ∈ S, s+l=N

lemma table (u : R.Contains L) (a : R.Anchors p q e f g h) :
    R.Table (L.length+2) (costsAt P p q e f g h L) := by
  intro l h w
  obtain ⟨s,b,c⟩ := w.attains h u a
  exact ⟨s,costsAt_iff.mpr b,c⟩

lemma Table.swap (t : R.Table N S) : R.swap.Table N S :=
  fun _ l h => t _ l h.swap

def Offers (R : Ribbon P x y z) (N : ℕ) (U : ℕ → ℕ → Prop) :=
  ∃ S : Row, R.Table N S ∧ ∀ a ∈ S, ∀ b ∈ S, U a b

lemma Offers.swap (o : R.Offers N U) : R.swap.Offers N U := by
  obtain ⟨S,h,g⟩ := o
  exact ⟨S,h.swap,g⟩

lemma Table.link_pair (t : R.Table N S) (a₁ : R.link a b) (a₂ : R.swap.link c d) :
    ∃ s ∈ S, s+(b+d+apart a c+3)=N := t _ (by omega) (direct a₁ a₂)

theorem Offers.intersection (o : R.Offers N U)
    (p : R.link i a) (q : R.link j b) (s : R.swap.link k c) (t : R.swap.link l d)
    (ij : i ≤ j) (kl : k ≤ l) : Two U (min j l-max i k) := by
  obtain ⟨S,g,m⟩ := o
  obtain ⟨w,hw,w₁⟩ := g.link_pair p s
  obtain ⟨x,hx,x₁⟩ := g.link_pair p t
  obtain ⟨y,hy,y₁⟩ := g.link_pair q s
  obtain ⟨z,hz,z₁⟩ := g.link_pair q t
  exact two_intersection (A:=(N:ℤ)-a-3) (B:=(N:ℤ)-b-3) (C:=-(c:ℤ)) (D:=-(d:ℤ))
    ij kl (by omega) (by omega) (by omega) (by omega) (m _ hw _ hx) (m _ hz _ hy)

lemma Offers.same_side (o : R.Offers N U)
    (p : R.link i a) (q : R.link j b) (s : R.swap.link k c) (t : R.swap.link l d)
    (ki : k ≤ i) (ij : i ≤ j) (jl : j ≤ l) : Two U (j-i) := by
  simpa only [min_eq_left jl,max_eq_left ki] using o.intersection p q s t ij (by omega)

lemma Offers.cross_side (o : R.Offers N U)
    (p : R.link i a) (q : R.link l b) (s : R.swap.link k c) (t : R.swap.link j d)
    (ki : k ≤ i) (ij : i ≤ j) (jl : j ≤ l) : Two U (j-i) := by
  simpa only [min_eq_right jl,max_eq_left ki] using o.intersection p q s t (by omega) (by omega)

theorem Offers.target_side (o : R.Offers N U)
    (p : R.link a i) (q : R.link b j) (s : R.swap.link k c) (t : R.swap.link l d)
    (ij : i ≤ j) (ka : k ≤ a) (kb : k ≤ b) (al : a ≤ l) (bl : b ≤ l) : Two U (j-i) := by
  obtain ⟨S,g,m⟩ := o
  obtain ⟨w,hw,w₁⟩ := g.link_pair p s
  obtain ⟨x,hx,x₁⟩ := g.link_pair q s
  obtain ⟨y,hy,y₁⟩ := g.link_pair p t
  obtain ⟨z,hz,z₁⟩ := g.link_pair q t
  apply two_second ij ka kb al bl _ _ (m _ hw _ hx) (m _ hy _ hz) <;> unfold apart at * <;> omega
end Ribbon
end CycleLengths.Shorten
