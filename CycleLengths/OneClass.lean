import CycleLengths.Projection
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} {a b d : ℕ} {C : Tracks G a b}

lemma Leg.tight {x y : V} {k : ℤ} {A B : ℕ → Prop} (h : C.Leg x y k A B) :
    C.Leg x y k (fun i => A i ∧ i ≤ a) (fun j => B j ∧ j ≤ b) := by
  obtain ⟨w,p,e,s⟩ := h
  refine ⟨w,p,e,?_⟩
  intro x hx
  rcases s x hx with ⟨i,u,v,z⟩|⟨i,u,v,z⟩
  · exact .inl ⟨i,u,⟨v,u⟩,z⟩
  exact .inr ⟨i,u,⟨v,u⟩,z⟩

lemma Twin.tight {x y z t : V} {k : ℤ} {A B : ℕ → Prop} (h : C.Twin x y z t k A B) :
    C.Twin x y z t k (span 0 a) (span 0 b) := by
  obtain ⟨l,u,_,_,_,_,e,p,q,d,g,_⟩ := h
  exact ⟨l,u,_,_,_,_,e,p.tight,q.tight,fun i x y => d i x.1 y.1,fun i x y => g i x.1 y.1,
    fun i v => ⟨Nat.zero_le _,v.elim And.right And.right⟩,
    fun i v => ⟨Nat.zero_le _,v.elim And.right And.right⟩⟩

namespace Connector
variable (M : Connector C)

lemma recover {t : ℕ} (h : t ∈ M.path.savings) :
    t ∈ C.costs ∨ ∃ z ∈ C.P.joined C.Q, z+t=M.n := by
  classical
  obtain ⟨_,k,l,w,p,e,_⟩ := mem_filter.mp h
  change M.graph.Walk 0 M.n at w
  have g := M.gap
  have v : M.val M.n = C.Q.v 0 := by simpa using M.valQ (Nat.zero_le b)
  have h' := M.project w (.inl (Nat.zero_le _)) (.inr ⟨Nat.sub_le _ _,le_rfl⟩) p
  unfold Projects at h'
  rw [M.valP (Nat.zero_le _),v] at h'
  rcases h' with u|⟨_,_,x,y,mode,pair⟩
  · have m : C.Turn 0 0 w.length :=
      u.grow rfl (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    obtain ⟨z,hz,eq⟩ := m.mem
    exact .inr ⟨z,hz,by omega⟩
  left
  rw [cost_iff]
  have sz : (w.length:ℤ) - (M.n-b-a:ℕ) = (a:ℤ)+b-t := by omega
  rw [sz] at pair
  rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [M.valP le_rfl,M.valQ le_rfl] at pair
    exact ⟨true,pair.tight⟩
  rw [M.valP le_rfl,M.valQ le_rfl] at pair
  exact ⟨false,pair.tight⟩

lemma modular (div : ∀ j ∈ C.costs, d ∣ j)
    (same : ∀ z ∈ C.P.joined C.Q, (z : ZMod d) = M.n) :
    d ∣ M.path.modulus := by
  apply Finset.dvd_gcd
  intro t ht
  rcases M.recover ht with v|⟨z,hz,eq⟩
  · exact div t v
  have h := same z hz
  rw [← eq,Nat.cast_add] at h
  have e : (t : ZMod d) = ↑(0 : ℕ) := by
    rw [Nat.cast_zero]
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  have q := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using q)
end Connector

theorem one_class (big : 2<d) (div : ∀ j ∈ C.costs, d ∣ j)
    (one : #(residues d (C.P.joined C.Q))=1) :
    C.covered ≤ 4*((a+b+1)/d+1) := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  let m := a+b+2
  let r := (x-(m:ZMod d)).val
  let M : Connector C := ⟨m+r,Nat.le_add_right _ _⟩
  have short : M.n ≤ a+b+1+d := by
    have w : r < d := ZMod.val_lt _
    change a+b+2+r ≤ _
    omega
  have same (z : ℕ) (hz : z ∈ C.P.joined C.Q) : (z : ZMod d) = M.n := by
    have v : (z : ZMod d) ∈ residues d (C.P.joined C.Q) := mem_image_of_mem _ hz
    rw [hx,mem_singleton] at v
    change (z:ZMod d) = ↑(m+r)
    rw [v,Nat.cast_add,show (r:ZMod d) = x-m from ZMod.natCast_zmod_val _]
    rw [add_comm,sub_add_cancel]
  have md := M.modular div same
  have le := M.covered_le
  by_cases pos : 0 < #M.path.vertices
  · have gp := (M.path.lemma3_4 pos).1
    have dpos : 0 < d := by omega
    have lo := Nat.le_of_dvd gp md
    have cl := (Segment.large_gcd (P:=M.path) (S:=M.path.chords)
      (fun i hi => Segment.valid i hi) (by omega)).1
    have high : M.path.longestSaving ≤ M.n := by
      classical
      apply Finset.sup_le
      intro i hi
      exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    have w := (Nat.div_le_div_left (a:=M.path.longestSaving) lo dpos).trans
      (Nat.div_le_div_right (high.trans short))
    rw [Nat.add_div_right _ dpos] at w
    exact le.trans (cl.trans (Nat.mul_le_mul_left _ w))
  omega
end CycleLengths.Links.Tracks
