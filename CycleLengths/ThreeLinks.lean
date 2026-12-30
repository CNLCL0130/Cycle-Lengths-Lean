import CycleLengths.Reflect
import CycleLengths.TripleMath
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph Shorten
variable {V : Type*} {G : SimpleGraph V} {a b i j k x y z : ℕ} {C : Tracks G a b}

theorem three_turn (p : C.Valid i x) (q : C.Valid j y) (r : C.Valid k z)
    (ij : i<j) (jk : j<k) (zy : z<y) (yx : y<x) :
    i+(x-y)+(k-j)+z+3 ∈ C.P.joined C.Q := by
  have f := (C.first (Nat.zero_le _) p.1).link p.2.2 (C.second yx.le p.2.1).flip
    (by intros;contradiction) (by intros;contradiction)
  have g := f.link q.2.2.symm (C.first jk.le r.1)
    (by simp only [span,void,or_false];intros;omega) (by intros;contradiction)
  have w := g.link r.2.2 (C.second (Nat.zero_le _) r.2.1).flip
    (by intros;contradiction) (by simp only [span,void,false_or,or_false];intros;omega)
  have t : C.Turn 0 0 (↑(i+(x-y)+(k-j)+z+3 : ℕ)) :=
    w.grow (by omega) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  obtain ⟨l,hl,e⟩ := t.mem
  rwa [show i+(x-y)+(k-j)+z+3=l by omega]

def Differences (C : Tracks G a b) (U : ℕ → ℕ → Prop) :=
  ∀ i ∈ C.P.joined C.Q, ∀ j ∈ C.P.joined C.Q, ∃ r s, U r s ∧ r+i=s+j

theorem two_three {U : ℕ → ℕ → Prop} (diff : C.Differences U)
    (p : C.Valid i x) (q : C.Valid j y) (r : C.Valid k z)
    (ij : i<j) (jk : j<k) (zy : z<y) (yx : y<x) : Two U 1 := by
  obtain ⟨a,b,g,h⟩ := diff _ (direct p) _ (three_turn p q r ij jk zy yx)
  obtain ⟨c,d,e,f⟩ := diff _ (direct r) _ (direct q)
  exact two_from_three (by omega) g e h f

def reverseFirst (C : Tracks G a b) : Tracks G a b :=
  ⟨C.P.flip,C.Q,fun _ _ _ hx => C.sep _ (Nat.sub_le _ _) _ hx⟩

lemma Valid.other (g : C.Valid i x) : C.reverseFirst.Valid (a-i) x := by
  refine ⟨Nat.sub_le _ _,g.2.1,?_⟩
  change G.Adj (C.P.v (a-(a-i))) _
  rw [Nat.sub_sub_self g.1]
  exact g.2.2

theorem unit_difference {S : Row} {f : ℕ → ℕ} {U : ℕ → ℕ → Prop} (fit : C.Fits S f)
    (size : 5 ≤ #S) (inj : Set.InjOn f ↑S) (use : C.Differences U)
    (rev : C.reverseFirst.Differences U) : Two U 1 := by
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,h⟩ := five size inj
  have p : C.Valid i (f i) := fit i hi
  have q : C.Valid j (f j) := fit j hj
  have r : C.Valid k (f k) := fit k hk
  rcases h with h|h
  · have := r.1
    exact two_three rev r.other q.other p.other (by omega) (by omega) h.1 h.2
  exact two_three use p q r ij jk h.1 h.2
end CycleLengths.Links.Tracks
