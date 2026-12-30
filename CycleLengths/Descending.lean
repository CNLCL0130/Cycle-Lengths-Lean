import CycleLengths.ChainDiff
namespace CycleLengths.Links
open Finset SimpleGraph
open scoped Pointwise
universe u

lemma diff_estimate {D A U : Finset ℤ} {p : ℕ} (pos : 0 < p) (le : #U ≤ p)
    (lo : p ≤ factor*#A)
    (rep : ∀ d ∈ D, ∃ i j, (∀ a ∈ A, a+i ∈ U) ∧ (∀ a ∈ A, a+j ∈ U) ∧ i-j=d) :
    #D ≤ factor*p := by
  classical
  let B := (U-A).filter fun x => ∀ a ∈ A, a+x ∈ U
  have n : 0 < #A := Nat.pos_of_mul_pos_left (pos.trans_le lo)
  obtain ⟨x,hx⟩ := card_pos.mp n
  have mem (z : ℤ) (h : ∀ a ∈ A, a+z ∈ U) : z ∈ B := by
    exact mem_filter.mpr ⟨mem_sub.mpr ⟨x+z,h x hx,x,hx,by omega⟩,h⟩
  have sub : D ⊆ B-B := by
    intro d hd
    obtain ⟨i,j,u,v,rfl⟩ := rep _ hd
    exact sub_mem_sub (mem _ u) (mem _ v)
  have sum : A+B ⊆ U := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    exact (mem_filter.mp hb).2 a ha
  exact (card_le_card sub).trans (cancel_two lo pos (two_pairs A B p ((card_le_card sum).trans le)))

namespace Tracks
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {C : Tracks G a b}
    {S : Row} {f : ℕ → ℕ} {m p : ℕ}

lemma descending_bound (ih : InductiveBound.{u} m cost) (size : #S ≤ m)
    (h : C.Fits S f) (pos : 0 < p) (g : Four (Before f) S (width*p))
    (U : Finset ℤ) (card : #U ≤ p)
    (full : ∀ T z, T ⊆ S → C.Transit T f true false z → z ∈ U) : False := by
  have wp : 0 < width*p := Nat.mul_pos (by decide) pos
  have na := card_pos.mp (wp.trans_le g.la)
  have nb := card_pos.mp (wp.trans_le g.lb)
  have nd := card_pos.mp (wp.trans_le g.ld)
  have nh := card_pos.mp (wp.trans_le g.lh)
  have sz : #g.A < m := by
    obtain ⟨x,hx⟩ := nb
    have v : x ∉ g.A := fun t => (lt_irrefl x) (g.ab x t x hx).1
    exact (card_lt_card ((ssubset_iff_of_subset g.sa).mpr ⟨x,g.sb hx,v⟩)).trans_le size
  obtain ⟨A,c,t⟩ := cross_transit ih sz (h.sub g.sa) na
  have low : p ≤ factor*#A := by
    have := g.la.trans c
    unfold cost width factor scale at *
    omega
  obtain ⟨n,flex,u⟩ := many_diffs (h.sub g.sd)
  obtain ⟨D,dc,rep⟩ := extend_differences flex (h.sub g.sb) (h.sub g.sh)
    nd nb nh g.bd g.bh g.dh false false
  have d : Before f g.A (g.B ∪ g.D ∪ g.H) := by
    intro x hx y hy
    rcases mem_union.mp hy with hy|hy
    · rcases mem_union.mp hy with hy|hy
      · exact g.ab _ hx _ hy
      exact g.ad _ hx _ hy
    exact g.ah _ hx _ hy
  have ne : (g.B ∪ g.D ∪ g.H).Nonempty := nh.mono subset_union_right
  have sub : g.A ∪ (g.B ∪ g.D ∪ g.H) ⊆ S :=
    union_subset g.sa (union_subset (union_subset g.sb g.sd) g.sh)
  have le : #D ≤ factor*p := by
    apply diff_estimate pos card low
    intro x hx
    obtain ⟨i,j,g,k,e⟩ := rep _ hx
    exact ⟨i,j,fun a ha => full _ _ sub ((t a ha).add g na ne d),
      fun a ha => full _ _ sub ((t a ha).add k na ne d),e⟩
  have w := g.ld
  unfold width factor scale at w le
  omega

def rev (C : Tracks G a b) : Tracks G a b where
  P := C.P
  Q := {
    v := fun i => C.Q.v (b-i)
    inj := by
      intro i j hi hj e
      have := C.Q.inj _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) e
      omega
    edge := by
      intro i hi
      have g := (C.Q.edge (b-(i+1)) (by omega)).symm
      rwa [show b-(i+1)+1=b-i by omega] at g
  }
  sep := fun _ hi _ _ => C.sep _ hi _ (Nat.sub_le _ _)

lemma reverse_full {T : Row} {z : ℤ} (h : C.rev.Transit T f true false z) (fit : C.rev.Fits T f) :
    z ∈ (C.P.joined C.Q).image (fun k : ℕ => (k:ℤ)-b) := by
  classical
  have e : Inside T f 0 0 (a+1) (b+1) := fun _ hx =>
    ⟨Nat.zero_le _,Nat.lt_succ_of_le (fit _ hx).1,Nat.zero_le _,Nat.lt_succ_of_le (fit _ hx).2.1⟩
  · have v := h 0 0 a b (Nat.zero_le _) le_rfl (Nat.zero_le _) le_rfl e
    simp only [rev,port,atSide,if_true,Bool.false_eq_true,if_false,Nat.sub_self,
      Nat.cast_zero,sub_zero] at v
    obtain ⟨w,g,l,r⟩ := v
    have q : C.Turn 0 0 ((b:ℤ)+z) := by
      refine ⟨w,g,l,?_⟩
      intro x hx
      rcases r _ hx with ⟨i,hi,_,eq⟩|⟨i,_,_,eq⟩
      · exact .inl ⟨i,hi,Nat.zero_le _,eq⟩
      exact .inr ⟨b-i,Nat.sub_le _ _,Nat.zero_le _,eq⟩
    obtain ⟨k,hk,eq⟩ := q.mem
    exact mem_image.mpr ⟨k,hk,by omega⟩

lemma descending (ih : InductiveBound.{u} m cost) (size : #S ≤ m) (h : C.Fits S f)
    (pos : 0 < #(C.P.joined C.Q)) (g : Four (Down f) S (width*#(C.P.joined C.Q))) :
    False := by
  let w := fun i => b-f i
  have fit : C.rev.Fits S w := by
    intro i hi
    obtain ⟨l,r,e⟩ := h i hi
    refine ⟨l,Nat.sub_le _ _,?_⟩
    change G.Adj (C.P.v i) (C.Q.v (b-(b-f i)))
    rwa [Nat.sub_sub_self r]
  have cv {X Y : Row} (sub : X ⊆ S) (d : Down f X Y) : Before w X Y := by
    intro i hi j hj
    obtain ⟨l,e⟩ := d i hi j hj
    have u := (h _ (sub hi)).2.1
    exact ⟨l,by unfold w;omega⟩
  let r : Four (Before w) S (width*#(C.P.joined C.Q)) :=
    ⟨g.A,g.B,g.D,g.H,g.sa,g.sb,g.sd,g.sh,g.la,g.lb,g.ld,g.lh,cv g.sa g.ab,
      cv g.sa g.ad,cv g.sa g.ah,cv g.sb g.bd,cv g.sb g.bh,cv g.sd g.dh⟩
  exact descending_bound ih size fit pos r
    ((C.P.joined C.Q).image (fun k : ℕ => (k:ℤ)-b)) card_image_le
    (fun _ _ sub t => reverse_full t (fit.sub sub))
end Tracks
end CycleLengths.Links
