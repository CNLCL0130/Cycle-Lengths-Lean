import CycleLengths.Mix
open Finset SimpleGraph
namespace CycleLengths
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n : ℕ}

namespace RingOrder
variable (C : RingOrder G n)

lemma incident (order : Fintype.card V = n) (deg : 3 ≤ G.minDegree) {x : ℕ} (hx : x<n) :
    ∃ p < n, ∃ j, 2 ≤ j ∧ 2*j ≤ n ∧ C.Chord p j ∧ (x=p ∨ x=rot n p j) := by
  have pos := C.pos
  let f := fun i : Fin n => C.atP x i.val
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j h => Fin.ext (C.distinct hx i.isLt j.isLt h), by rw [Fintype.card_fin,order]⟩
  have hh : ¬ G.neighborFinset (C.v x) ⊆ {C.atP x 1,C.atP x (n-1)} := by
    intro sub
    have le := (card_le_card sub).trans card_le_two
    rw [card_neighborFinset_eq_degree] at le
    have := G.minDegree_le_degree (C.v x)
    omega
  obtain ⟨z,hz,out⟩ := not_subset.mp hh
  obtain ⟨⟨t,ht⟩,rfl⟩ := bij.2 z
  have edge : G.Adj (C.v x) (C.atP x t) := (G.mem_neighborFinset _ _).mp hz
  change C.atP x t ∉ _ at out
  have t0 : t ≠ 0 := by
    rintro rfl
    exact edge.ne (by simp [atP,rot,Nat.mod_eq_of_lt hx])
  have t1 : t ≠ 1 := fun e => out (by simp [e])
  have t2 : t ≠ n-1 := fun e => out (by simp [e])
  by_cases small : 2*t ≤ n
  · exact ⟨x,hx,t,by omega,small,edge,.inl rfl⟩
  have rev : rot n (rot n x t) (n-t) = x := by
    unfold rot
    rw [Nat.mod_add_mod,show x+t+(n-t)=x+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hx]
  refine ⟨rot n x t,Nat.mod_lt _ (by omega),n-t,by omega,by omega,?_,.inr rev.symm⟩
  rw [Chord,atP,rev]
  exact edge.symm

/-- Finite exact result. The additional assumption is a packing of at least
ceil(n/6)-floor(n/100000) edge-disjoint three-edge arcs in this cycle. -/
theorem sharp_of_many (order : Fintype.card V = n) (deg : 3 ≤ G.minDegree)
    (hn : 100000 ≤ n) {A : Finset Arc} (ha : C.Many A)
    (large : ceil6 n ≤ #A+n/100000) : ceil6 n+3 ≤ #(spectrum G) := by
  classical
  by_contra! bad
  obtain ⟨T,st,e⟩ := exists_subset_card_eq (min_le_right (ceil6 n) #A)
  have ht : C.Many T := ⟨ha.1.restrict st,fun i hi => ha.2 i (st hi)⟩
  let S := ((range n) ×ˢ (range n)).filter (fun i => C.Valid i ∧ wt i ≤ n/10000)
  have val (i) (hi : i ∈ S) := (mem_filter.mp hi).2
  have cover : range n ⊆ S.biUnion (cVert n src wt) := by
    intro x hx
    obtain ⟨p,hp,j,hj,half,ch,ends⟩ := C.incident order deg (mem_range.mp hx)
    obtain ⟨w,eq,u,small⟩ := C.short_chord hn ht (by omega) (by omega)
      (by omega) hp hj half ch
    subst j
    have mem : (p,w) ∈ S := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr hp,mem_range.mpr (show w<n by omega)⟩,
      ⟨hp,u,by change 5*(2*w+1) ≤ n;omega,ch⟩,small⟩
    refine mem_biUnion.mpr ⟨(p,w),mem,?_⟩
    change x ∈ (Icc 0 (2*w+1)).image (rot n p)
    rcases ends with h|h
    · exact mem_image.mpr ⟨0,mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩,by
        rw [rot,Nat.add_zero,Nat.mod_eq_of_lt hp,h]⟩
    exact mem_image.mpr ⟨2*w+1,mem_Icc.mpr ⟨Nat.zero_le _,le_rfl⟩,h.symm⟩
  obtain ⟨B,sb,pb,award,_⟩ := C.lemma3_1_cycle S src wt (fun i h => (val i h).1.1)
    (fun i h => (val i h).1.2.2.1) (fun i h => (val i h).1.2.1) (fun i h => (val i h).1.2.2.2)
  have low := card_le_card cover
  rw [card_range] at low
  exact (not_le_of_gt bad) (C.finish hn ha large (fun i h => (val i (sb h)).1)
    pb (fun i h => (val i (sb h)).2) (award.shrink low id))
end RingOrder

omit [DecidableRel G.Adj] in
lemma hamilton_order (h : G.IsHamiltonian) (hn : 2 ≤ Fintype.card V) :
    Nonempty (RingOrder G (Fintype.card V)) := by
  obtain ⟨x,p,hp⟩ := h (by omega)
  exact ⟨hp.length_eq ▸ RingOrder.ofCycle hp.isCycle⟩

/-- Uniform quantifier version of Lemma 4.1. A proposition, not an axiom. -/
def Stability : Prop :=
  ∀ d : ℕ, 0 < d → ∃ e N : ℕ, 0 < e ∧
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let n := Fintype.card V
    N ≤ n → 3 ≤ G.minDegree → #(spectrum G) ≤ ceil6 n + n/e →
    ∀ C : RingOrder G n, ∃ A, C.Many A ∧ ceil6 n ≤ #A + n/d

def Theorem2 : Prop :=
  ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsHamiltonian → 3 ≤ G.minDegree →
    ceil6 (Fintype.card V) + 3 ≤ #(spectrum G)

def Theorem1 : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsHamiltonian → 3 ≤ G.minDegree →
    Fintype.card V ≤ D * #(spectrum G)

theorem theorem2_of_stability (stab : Stability.{u}) : Theorem2.{u} := by
  obtain ⟨e,N,ep,h⟩ := stab 100000 (by decide)
  refine ⟨max 100000 (max N (2*e)),?_⟩
  intro V _ _ G _ hn ham deg
  by_contra! bad
  obtain ⟨C⟩ := hamilton_order ham (by omega)
  have d : 2 ≤ Fintype.card V / e := (Nat.le_div_iff_mul_le ep).mpr (by omega)
  obtain ⟨A,ha,large⟩ := h V G (by omega) deg (by omega) C
  exact (not_le_of_gt bad) (C.sharp_of_many rfl deg (by omega) ha large)

theorem theorem1_of_theorem2 (sharp : Theorem2.{u}) : Theorem1.{u} := by
  obtain ⟨N,h⟩ := sharp
  refine ⟨max N 6,by omega,?_⟩
  intro V _ _ G _ ham deg
  by_cases big : N ≤ Fintype.card V
  · have := h V G big ham deg
    have := ceil6_spec (Fintype.card V)
    have := Nat.mul_le_mul_right #(spectrum G) (show 6 ≤ max N 6 by omega)
    omega
  have ne : Fintype.card V ≠ 1 := by
    intro eq
    have pos : 0 < Fintype.card V := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp pos
    have b := card_le_univ (G.neighborFinset v)
    rw [card_neighborFinset_eq_degree] at b
    have := G.minDegree_le_degree v
    omega
  obtain ⟨x,p,hp⟩ := ham ne
  have one : 1 ≤ #(spectrum G) := card_pos.mpr ⟨p.length,mem_spectrum.mpr ⟨x,p,hp.isCycle,rfl⟩⟩
  have := Nat.mul_le_mul_left (max N 6) one
  omega
end CycleLengths
