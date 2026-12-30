import CycleLengths.ExactBound
namespace CycleLengths.Example
open Finset SimpleGraph
variable {n a b i j k l x y z m s r p u : ℕ} {f h : ℕ → ℕ} {R : ℕ → ℕ → Prop}
  {G : SimpleGraph (Fin (n+1))} {C : RingOrder G l}

def link (R : ℕ → ℕ → Prop) (a b : ℕ) := R a b ∨ R b a
def across (n a b : ℕ) := (a=0 ∧ b=n) ∨ (b=0 ∧ a=n)

def graph (n : ℕ) (R : ℕ → ℕ → Prop) : SimpleGraph (Fin (n+1)) where
  Adj i j := i ≠ j ∧ (link R i.val j.val ∨ across n i.val j.val)
  symm := fun _ _ h => ⟨h.1.symm,h.2.imp Or.symm Or.symm⟩
  loopless := fun _ e => e.1 rfl

def ix (n i : ℕ) : Fin (n+1) := ⟨i%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
lemma ix_val (a : i ≤ n) : (ix n i).val=i := Nat.mod_eq_of_lt (Nat.lt_succ_of_le a)
lemma ix_inj (a : i ≤ n) (b : j ≤ n) (e : ix n i=ix n j) : i=j :=
  (ix_val a).symm.trans ((congrArg Fin.val e).trans (ix_val b))

lemma adjacent (a : i ≤ n) (b : j ≤ n) (ne : i ≠ j) (e : R i j) :
    (graph n R).Adj (ix n i) (ix n j) :=
  ⟨fun h => ne (ix_inj a b h),.inl (.inl (by rwa [ix_val a,ix_val b]))⟩

structure Backbone (n : ℕ) (R : ℕ → ℕ → Prop) : Prop where
  pos : 2 ≤ n
  step : ∀ i<n, R i (i+1)

def Backbone.ring (v : Backbone n R) : RingOrder (graph n R) (n+1) where
  v := ix n
  pos := by have := v.pos;omega
  inj _ _ a b := ix_inj (by omega) (by omega)
  edge i a := by
    by_cases h : i<n
    · rw [Nat.mod_eq_of_lt (by omega : i+1<n+1)]
      exact adjacent h.le h (by omega) (v.step _ h)
    have z := v.pos
    rw [show i=n by omega,Nat.mod_self]
    exact ⟨fun e => by have := ix_inj le_rfl (Nat.zero_le _) e;omega,
      .inr (.inr ⟨ix_val (Nat.zero_le _),ix_val le_rfl⟩)⟩

lemma hamilton_full (e : HasLength G (n+1)) : G.IsHamiltonian := by
  intro _
  obtain ⟨x,w,p,z⟩ := e
  refine ⟨x,w,Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.mpr ⟨p,?_⟩⟩
  intro i
  have full : w.support.tail.toFinset=univ := by
    apply eq_univ_of_card
    rw [List.toFinset_card_of_nodup p.support_nodup,List.length_tail,Walk.length_support,z,
      Nat.add_sub_cancel,Fintype.card_fin]
  have u : i ∈ w.support.tail := List.mem_toFinset.mp (by rw [full];simp)
  have := List.count_pos_iff.mpr u
  have := List.nodup_iff_count_le_one.mp p.support_nodup i
  omega

lemma Backbone.hamilton (v : Backbone n R) : (graph n R).IsHamiltonian := by
  let s := Cutting.originalLine v.ring
  have e : n+1-0 ∈ spectrum (graph n R) :=
    (Cutting.original_closes v.ring).spectrum s.zero (by have := v.pos;omega)
  exact hamilton_full (mem_spectrum.mp e)
end CycleLengths.Example
