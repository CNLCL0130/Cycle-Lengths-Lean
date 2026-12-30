import CycleLengths.OneClass
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} {a b d : ℕ} {C : Tracks G a b}
  {x y u v i j : ℕ}

def Valid (C : Tracks G a b) (x y : ℕ) :=
  x ≤ a ∧ y ≤ b ∧ G.Adj (C.P.v x) (C.Q.v y)
def Divisible (C : Tracks G a b) (d : ℕ) := ∀ j ∈ C.costs, d ∣ j

lemma Valid.swap (h : C.Valid x y) : C.swap.Valid y x := ⟨h.2.1,h.1,h.2.2.symm⟩
lemma Divisible.swap (h : C.Divisible d) : C.swap.Divisible d :=
  fun j hj => h j (cost_swap (C:=C.swap) hj)
lemma Divisible.modulus (h : C.Divisible d) : d ∣ C.P.modulus :=
  Finset.dvd_gcd (fun _ hx => h _ (cost_first hx))

lemma direct (h : C.Valid x y) : x+y+1 ∈ C.P.joined C.Q := by
  have l := (C.first (Nat.zero_le _) h.1).link h.2.2 (C.second (Nat.zero_le _) h.2.1).flip
    (by intros;contradiction) (by intros;contradiction)
  have w : C.Turn 0 0 ((x:ℤ)+y+1) :=
    l.grow (by omega) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  obtain ⟨k,hk,e⟩ := w.mem
  rwa [show x+y+1=k by omega]

lemma crossing_cost (h : C.Valid x y) (g : C.Valid u v) (ux : u < x) (yv : y < v) :
    x+v-u-y-2 ∈ C.costs := by
  have l := (simple g.1 g.2.1 g.2.2).1.extend (Nat.zero_le _) g.2.1 g.1 le_rfl
  have r := (simple h.1 h.2.1 h.2.2).2.extend h.1 (Nat.zero_le _) le_rfl h.2.1 le_rfl le_rfl
  have z := pair_cross l r ux yv (Nat.zero_le _) h.1 (Nat.zero_le _) g.2.1
  rw [cost_iff]
  convert z using 1
  omega

lemma bypass_cost (h : C.Valid x y) (g : C.Valid u v)
    (ch : C.P.chord i j) (ix : i < x) (xu : x ≤ u) (uj : u < j) (yv : y < v) :
    (j-i-1)+(x+v)-(u+y+2) ∈ C.costs := by
  obtain ⟨l,jb,ed⟩ := ch
  have := g.2.1
  have p := (C.first (Nat.zero_le i) (by omega)).link ed (C.first jb le_rfl)
    (by simp only [span];intros;omega) (by intros;contradiction)
  have q := (C.second (Nat.zero_le _) h.2.1).link h.2.2.symm (C.first xu g.1)
    (by intros;contradiction) (by intros;contradiction)
  have r := q.link g.2.2 (C.second g.2.1 le_rfl) (by intros;contradiction)
    (by simp only [span,void,or_false];intros;omega)
  rw [cost_iff]
  refine ⟨true,_,_,_,_,_,_,?_,p,r,?_,?_,?_,?_⟩
  · omega
  · simp only [span,void,false_or,or_false];intros;omega
  · simp [void]
  · simp only [span,void,false_or,or_false];intros;omega
  simp only [span,void,false_or,or_false];intros;omega

def code (d x y : ℕ) := (x:ZMod d)-y
lemma congruent {a b : ℕ} (h : b ≤ a) (g : d ∣ a-b) : (a:ZMod d) = b := by
  rw [← sub_eq_zero,← Nat.cast_sub h]
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr g

lemma code_eq (h : ((x+v:ℕ):ZMod d) = ((u+y+2:ℕ):ZMod d)) :
    code d x y - code d u v = 2 := by
  unfold code
  calc
    _ = ((x+v:ℕ):ZMod d) - ((u+y:ℕ):ZMod d) := by simp only [Nat.cast_add];ring
    _ = 2 := by rw [h,Nat.cast_add (u+y),Nat.cast_ofNat];ring

lemma reversed_mod (div : C.Divisible d) (h : C.Valid x y) (g : C.Valid u v)
    (ux : u < x) (yv : y < v) : code d x y - code d u v = 2 := by
  have e := div _ (crossing_cost h g ux yv)
  rw [show x+v-u-y-2 = x+v-(u+y+2) by omega] at e
  exact code_eq (congruent (by omega) e)

theorem link_mod (div : C.Divisible d) (h : C.Valid x y) (g : C.Valid u v)
    (ch : C.P.chord i j) (ix : i < x) (_xj : x < j)
    (iu : i < u) (uj : u < j) (yv : y < v) : code d x y - code d u v = 2 := by
  rcases lt_or_ge u x with l|l
  · exact reversed_mod div h g l yv
  have e := div _ (bypass_cost h g ch ix l uj yv)
  have r := div _ (cost_first (Segment.single ch))
  have t := congruent (by omega : u+y+2 ≤ (j-i-1)+(x+v)) e
  rw [Nat.cast_add (j-i-1),(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr r,zero_add] at t
  exact code_eq t

lemma triple_mod {x y z : ZMod d} (big : 2<d) (h : x-y=2) (k : y-z=2) (m : x-z=2) :
    False := by
  have v : x-z = x-y+(y-z) := by ring
  rw [h,k,m] at v
  have w : (2:ZMod d)=0 := add_left_cancel (v.symm.trans (add_zero _).symm)
  have dvd : d ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 d).mp (by simpa using w)
  exact not_le_of_gt big (Nat.le_of_dvd (by decide) dvd)
end CycleLengths.Links.Tracks
