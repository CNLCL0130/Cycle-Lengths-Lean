import Mathlib.Algebra.GCDMonoid.Nat
import CycleLengths.Walks
import Mathlib.Algebra.GCDMonoid.Finset

namespace CycleLengths
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

structure Segment (G : SimpleGraph V) (n : ℕ) where
  v : ℕ → V
  inj : ∀ i j, i ≤ n → j ≤ n → v i = v j → i=j
  edge : ∀ i, i < n → G.Adj (v i) (v (i+1))

namespace Segment
variable (P : Segment G n)

/-- All walks in the savings definition are required to be simple and
to stay on the given path's vertex set. G specifies the allowed edges. -/
def Piece (a b k : ℕ) (R : ℕ → Prop) : Prop :=
  ∃ p : G.Walk (P.v a) (P.v b), p.IsPath ∧ p.length=k ∧
    ∀ x ∈ p.support, ∃ i ≤ n, R i ∧ P.v i=x

noncomputable def savings : Finset ℕ := by
  classical
  exact (range (n+1)).filter fun t => ∃ k, k+t=n ∧ P.Piece 0 n k (fun _ => True)
noncomputable def modulus := P.savings.gcd id
noncomputable def longestSaving := P.savings.sup id

def chord (i j : ℕ) := i+1 < j ∧ j ≤ n ∧ G.Adj (P.v i) (P.v j)

variable {P} {a b c d p q r m k : ℕ} {R T : ℕ → Prop}

lemma Piece.reverse (h : P.Piece a b k R) : P.Piece b a k R := by
  obtain ⟨w,g,e,s⟩ := h
  exact ⟨w.reverse,g.reverse,by rw [Walk.length_reverse,e],fun x hx =>
    s x (by simpa [Walk.support_reverse] using hx)⟩

lemma Piece.link (h : P.Piece a b k R) (e : G.Adj (P.v b) (P.v c))
    (j : P.Piece c d m T) (dis : ∀ i, R i → T i → False) :
    P.Piece a d (k+(m+1)) (fun i => R i ∨ T i) := by
  obtain ⟨f,hf,lf,sf⟩ := h
  obtain ⟨g,hg,lg,sg⟩ := j
  have eq : (f.append (g.cons e)).support = f.support ++ g.support := by
    rw [Walk.support_append,Walk.support_cons,List.tail_cons]
  refine ⟨f.append (g.cons e),?_,by rw [Walk.length_append,Walk.length_cons,lf,lg],?_⟩
  · rw [Walk.isPath_def,eq,List.nodup_append]
    refine ⟨hf.support_nodup,hg.support_nodup,List.disjoint_left.mpr ?_⟩
    intro x hx hy
    obtain ⟨i,hi,ri,vi⟩ := sf x hx
    obtain ⟨l,hl,tl,vl⟩ := sg x hy
    have h := P.inj i l hi hl (vi.trans vl.symm)
    exact dis i ri (h.symm ▸ tl)
  intro x hx
  rw [eq,List.mem_append] at hx
  rcases hx with u|u
  · obtain ⟨i,hi,ri,vi⟩ := sf x u
    exact ⟨i,hi,.inl ri,vi⟩
  obtain ⟨i,hi,ti,vi⟩ := sg x u
  exact ⟨i,hi,.inr ti,vi⟩

lemma Piece.save {t : ℕ} (h : P.Piece 0 n k R) (he : k+t=n) : t ∈ P.savings := by
  obtain ⟨w,g,e,s⟩ := h
  classical
  unfold savings
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),k,he,w,g,e,?_⟩
  intro x hx
  obtain ⟨i,hi,_,vi⟩ := s _ hx
  exact ⟨i,hi,trivial,vi⟩

lemma straight (P : Segment G n) (h : a ≤ b) (t : b ≤ n) :
    P.Piece a b (b-a) (fun i => a ≤ i ∧ i ≤ b) := by
  have z : Route G P.v a b (b-a) := Route.straight h (fun i _ hi => P.edge _ (by omega))
  obtain ⟨w,g,e,s⟩ := z.toPath (fun i j _ l _ r => P.inj i j (by omega) (by omega))
  refine ⟨w,g,e,?_⟩
  intro x hx
  obtain ⟨i,l,r,v⟩ := s x hx
  exact ⟨i,by omega,⟨l,r⟩,v⟩

lemma zero (P : Segment G n) : 0 ∈ P.savings :=
  (P.straight (Nat.zero_le n) le_rfl).save (by omega)

lemma dvd {s : ℕ} (h : s ∈ P.savings) : P.modulus ∣ s := gcd_dvd (f := id) h
lemma le_max {s : ℕ} (h : s ∈ P.savings) : s ≤ P.longestSaving := le_sup (f := id) h

lemma single (h : P.chord a b) : b-a-1 ∈ P.savings := by
  obtain ⟨l,r,e⟩ := h
  have f := P.straight (Nat.zero_le a) (by omega)
  have g := P.straight r le_rfl
  exact (f.link e g (by intros;omega)).save (by omega)

lemma cross (ap : P.chord a p) (bq : P.chord b q)
    (ab : a<b) (bp : b<p) (pq : p<q) : P.modulus ∣ 2*(p-b) := by
  have d₁ := dvd (single ap)
  have d₂ := dvd (single bq)
  obtain ⟨l,r,e⟩ := ap
  obtain ⟨l',r',e'⟩ := bq
  have f := P.straight (Nat.zero_le a) (by omega)
  have g := (P.straight bp.le r).reverse
  have h := P.straight r' le_rfl
  have u := (f.link e g (by intros;omega)).link e' h (by intros;omega)
  have z := dvd (u.save (t := b-a-1+(q-p-1)) (by omega))
  have w := Nat.dvd_sub (Nat.dvd_add d₁ d₂) z
  rwa [show p-a-1+(q-b-1)-(b-a-1+(q-p-1)) = 2*(p-b) by omega] at w

/-- No two distinct right ends beyond p can both cross a fixed chord ap. -/
lemma unique_later (big : 2 < P.modulus) (ap : P.chord a p) (br : P.chord b r)
    (cq : P.chord c q) (ab : a<b) (ac : a<c) (bp : b<p) (cp : c<p)
    (pq : p<q) (qr : q<r) : False := by
  have u := cross ap br ab bp (by omega)
  have v := cross ap cq ac cp pq
  have w := dvd (single cq)
  apply (not_le_of_gt big)
  apply Nat.le_of_dvd (by decide : 0 < 2)
  by_cases bc : c < b
  · have h := cross cq br bc (by omega) qr
    have e := Nat.dvd_sub (Nat.dvd_add (Nat.dvd_sub v u) h) (dvd_mul_of_dvd_right w 2)
    rwa [show 2*(p-c)-2*(p-b)+2*(q-b)-2*(q-c-1) = 2 by omega] at e
  have d₁ := dvd (single ap)
  have d₂ := dvd (single br)
  obtain ⟨l,t,e⟩ := ap
  obtain ⟨l',t',e'⟩ := br
  obtain ⟨l'',t'',e''⟩ := cq
  have f := P.straight (Nat.zero_le a) (by omega)
  have g := P.straight pq.le t''
  have h := (P.straight (show b ≤ c by omega) (by omega)).reverse
  have i := P.straight t' le_rfl
  have z := ((f.link e g (by intros;omega)).link e''.symm h
    (by intros;omega)).link e' i (by intros;omega)
  have ds := dvd (z.save (t := b-a+(p-c)+(r-q)-3) (by omega))
  have dd := Nat.dvd_sub (Nat.dvd_add d₁ d₂) (Nat.dvd_add (Nat.dvd_add w (Nat.dvd_sub u v)) ds)
  rwa [show p-a-1+(r-b-1)-(q-c-1+(2*(p-b)-2*(p-c))+(b-a+(p-c)+(r-q)-3)) = 2 by omega] at dd
end Segment
end CycleLengths
