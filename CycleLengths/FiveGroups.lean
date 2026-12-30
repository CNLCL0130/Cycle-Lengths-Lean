import CycleLengths.RankSelection
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι κ : Type*} {S : Finset ι} {X Y U V : ι → ℕ} {s : ℕ} {i : ι}

def groupStep (X Y : ι → ℕ) (o : Bool × Bool) (u v : ι × ι) :=
  max (X u.1) (X u.2) < min (X v.1) (X v.2) ∧
  earlier o.1 (Y u.1) (Y v.1) ∧ earlier o.2 (Y u.2) (Y v.2)

def Middle (P : ι × ι → Prop) (X Y : ι → ℕ) (u : ι × ι) :=
  P u ∧ ∃ o a b c d, P a ∧ P b ∧ P c ∧ P d ∧
    groupStep X Y o a b ∧ groupStep X Y o b u ∧
    groupStep X Y o u c ∧ groupStep X Y o c d

lemma Centre.middle {B : Finset (ι × ι)} {u : ι × ι}
    (equal : ∀ j ∈ B, X j.1=X j.2) (m : u ∈ B)
    (h : Centre B (fun j => X j.1) (fun j => Y j.1) (fun j => Y j.2) u) :
    Middle (· ∈ B) X Y u := by
  obtain ⟨o,a,ha,b,hb,c,hc,d,hd,l,p,q,r⟩ := h
  have v (i) (hi : i ∈ B) (j) (hj : j ∈ B)
      (w : nextCell (fun j => X j.1) (fun j => Y j.1) (fun j => Y j.2) o i j) :
      groupStep X Y o i j := by
    refine ⟨?_,w.2⟩
    rw [← equal i hi,← equal j hj,max_self,min_self]
    exact w.1
  exact ⟨m,o,a,b,c,d,ha,hb,hc,hd,v a ha b hb l,v b hb u m p,v u m c hc q,v c hc d hd r⟩

def sides (S : Finset ι) (V : ι → ℕ) (t : ℕ) (u : ι × ι) :=
  u.1 ∈ S ∧ u.2 ∈ S ∧ V u.1 ≤ t ∧ t < V u.2

def Ready (S : Finset ι) (U V : ι → ℕ) (i : ι) :=
  ∃ t j, Middle (sides S V t) U V (i,j) ∨ Middle (sides S V t) U V (j,i)

def resolves (S : Finset ι) (X U : ι → ℕ) (s : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, X i+s ≤ X j → U i<U j

theorem ten (h : trail S X Y s 9 i) (x : resolves S X U s) (y : resolves S Y V s) :
    ∃ j ∈ S, Ready S U V j := by
  obtain ⟨p,_,m,v⟩ := h
  have step (a c : ℕ) (l : a<c) (r : c ≤ 9) :
      U (p a)<U (p c) ∧ (if a%2=0 then V (p a)<V (p c) else V (p c)<V (p a)) := by
    obtain ⟨g,z⟩ := v a c l r
    have w := m a (l.le.trans r)
    have q := m c r
    refine ⟨x _ w _ q g,?_⟩
    unfold zig at z
    split at z <;> rename_i e
    · rw [if_pos e];exact y _ w _ q z
    rw [if_neg e];exact y _ q _ w z
  have pair (a : ℕ) (b : a ≤ 4) :
      sides S V (V (p 8)) (p (2*a),p (2*a+1)) := by
    refine ⟨m _ (by omega),m _ (by omega),?_,?_⟩
    · rcases lt_or_eq_of_le (show 2*a ≤ 8 by omega) with lt|eq
      · have z := (step _ 8 lt (by decide)).2
        rw [if_pos (by omega)] at z
        exact z.le
      rw [eq]
    by_cases t : a=4
    · subst a
      exact (step 8 9 (by decide) (by decide)).2
    have z := (step (2*a+1) 8 (by omega) (by decide)).2
    rw [if_neg (by omega)] at z
    exact z
  have link (a : ℕ) (b : a<4) :
      groupStep U V (true,false) (p (2*a),p (2*a+1)) (p (2*(a+1)),p (2*(a+1)+1)) := by
    have u := (step (2*a) (2*a+1) (by omega) (by omega)).1
    have w := (step (2*a+1) (2*(a+1)) (by omega) (by omega)).1
    have z := (step (2*(a+1)) (2*(a+1)+1) (by omega) (by omega)).1
    have g := (step (2*a) (2*(a+1)) (by omega) (by omega)).2
    have f := (step (2*a+1) (2*(a+1)+1) (by omega) (by omega)).2
    rw [if_pos (by omega)] at g
    rw [if_neg (by omega)] at f
    exact ⟨by dsimp only;omega,g,f⟩
  exact ⟨p 4,m 4 (by decide),V (p 8),p 5,.inl
    ⟨pair 2 (by decide),(true,false),_,_,_,_,pair 0 (by decide),pair 1 (by decide),
      pair 3 (by decide),pair 4 (by decide),link 0 (by decide),link 1 (by decide),
      link 2 (by decide),link 3 (by decide)⟩⟩
end CycleLengths.Shorten
