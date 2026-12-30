import CycleLengths.RegularCost
import CycleLengths.PathCount
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
universe u
variable {n k K r d g : ℕ} {T M W Y : Row} {f : ℕ → ℕ} {E : LinksSet} {D : List ℕ}
    {α : Type u} {Γ : SimpleGraph α} {P : Segment Γ n}

lemma intact_drop (v : Intact (n+1) W D) : dropped n D ⊆ W := by
  intro x hx
  obtain ⟨h,z⟩ := mem_sdiff.mp hx
  by_contra e
  exact z (List.mem_toFinset.mpr (v.mem _ (mem_range.mp h) e))

lemma RegularData.real (v : RegularData.{u} n k r T f M D W Y E g) (wire : Wired P T f) :
    ∃ b : Reroute P D, Excluding b.path (placed D Y) (2*capacity n k r) (44*k) (3*k) g :=
  ⟨_,v.scheme ((v.route.enlarge v.edges).real wire) wire⟩

lemma RegularData.loss (v : RegularData.{u} n k r T f M D W Y E g)
    (l : d*Shorten.width T f W ≤ 24*(n+1)) :
    d*#(dropped n D) ≤ 24*(n+1) ∧ Disjoint M (dropped n D) ∧ #(placed D Y)=#Y :=
  ⟨(Nat.mul_le_mul_left _ ((card_le_card (intact_drop v.intact)).trans
    (Nat.le_add_right _ _))).trans l,v.free.mono_right (intact_drop v.intact),placed_count v.mem⟩

structure SizeControl (d n k r g : ℕ) : Prop where
  large : d ≤ k
  root : d*(g+1) ≤ k.sqrt
  width : k*capacity n k r ≤ 3*(n+1)
  lower : 2*(n+1) ≤ k*capacity n k r
  groups : d*((g+1)*(2*capacity n k r)) ≤ 6*(n+1)
  scale : d ≤ k/2 ∧ (d/2*g)^2 ≤ k/2 ∧ 44*k+2*(3*k) ≤ 100*(k/2+1) ∧
    2*capacity n k r ≤ unitWidth (3*(n+1)) (k/2)

/-- Regularisation for the symbol packing. The scale used to report interval
sizes is half the number of grid cells on the padded line, rounded down. -/
theorem lemma3_9 (a : Packed (n+1) T f M d r K) (ar : Arrows (n+1) T f)
    (cap : ∀ x, #(heads T f {x}) ≤ r) (skip : Skips T f) (hd : 4 ≤ d)
    (l : d*K*(r+1) ≤ n+1) (marks : d*#M*(r+1) ≤ n+1) :
    ∃ k ≤ K, ∃ g D W Y E, RegularData.{u} n k r T f M D W Y E g ∧ SizeControl d n k r g ∧
      d*Shorten.width T f W ≤ 24*(n+1) ∧ d*#(T \ Y) ≤ 150*(n+1) := by
  obtain ⟨k,h,s⟩ := packed_rows a ar cap (by omega)
  obtain ⟨g,D,W,Y,E,v,b,c,e⟩ := assemble.{u} s ar cap skip (by omega)
  have p := s.1
  have z := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d h)).trans l
  have u : 0<k := by omega
  refine ⟨k,h,g,D,W,Y,E,v,⟨p,b,capacity_bound hd u z,?_,group_width hd u z b,
    exact_scale hd u z b⟩,(Nat.mul_le_mul_left _ c).trans (held_bound (by omega) z b),
    e.trans (cost_all hd u z marks b)⟩
  exact (unit_large u).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

lemma SizeControl.suitable {N t m j l x : ℕ}
    (c : SizeControl d n k r g) (hd : 0<d) (s : N ≤ m+1)
    (ratio : n+1 ≤ 8*(m+1)) (high : k*t ≤ n+1) (large : 48*t ≤ d)
    (a : j ≤ 44*k) (b : l ≤ 3*k) (e : x ≤ g) :
    Segment.suitable 2400 t N m (2*capacity n k r) j l x := by
  have p := hd.trans_le c.large
  have high' : t ≤ capacity n k r :=
    Nat.le_of_mul_le_mul_left (high.trans (by have := c.lower;omega)) p
  have pieces := Nat.mul_le_mul_right (2*capacity n k r) (show j+l ≤ 47*k by omega)
  have groups := (Nat.mul_le_mul_right _ large).trans c.groups
  have less := Nat.mul_le_mul_left t (Nat.mul_le_mul_right (2*capacity n k r)
    (Nat.succ_le_succ e))
  exact ⟨s,by omega,by linarith [c.width],by linarith⟩
end CycleLengths.Arrangement
