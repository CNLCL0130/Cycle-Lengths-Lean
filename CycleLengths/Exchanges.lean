import CycleLengths.Decode
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}

def Cyclic3 (r a d e k g h : ℕ) :=
  (d+r<e ∧ k+r<g) ∨ (k+r<g ∧ h+r<a) ∨ (h+r<a ∧ d+r<e)

structure Eight (r a x y d e k g h : ℕ) : Prop where
  onX : a+r<min x y ∧ min x y+r<max x y ∧ max x y+r<d
  onY : e+r<k
  onZ : g+r<h
  order : Cyclic3 r a d e k g h

def Pattern4 (R : ℕ → ℕ → Prop) (p q : Bool) (a x y d e k g h : ℕ) :=
  (if p && q then R a g ∧ R d k else R a (if p then e else k) ∧ R d (if q then h else g)) ∧
    R x (middleY p q e k) ∧ R y (middleZ p q g h)

def cutFour (a x y d e k g h : ℕ) :=
  Ioo a (min x y) ∪ Ioo (max x y) d ∪ Ioo e k ∪ Ioo g h

def spanFour (a x y d e k g h : ℕ) :=
  Icc a (min x y) ∪ Icc (max x y) d ∪ Icc e k ∪ Icc g h

/-- The allowed changes on an indexed path. X is precisely the set of omitted vertices. -/
inductive Exchange (n : ℕ) (T : Row) (f : ℕ → ℕ) (M : Row) : Row → Prop
  | two {a b c d : ℕ} (ab : a<b) (bc : b<c) (cd : c<d) (dn : d ≤ n)
      (l : Disjoint (Icc a b) M) (u : Disjoint (Icc c d) M)
      (ac : UsesArrow T f a c) (bd : UsesArrow T f b d) :
      Exchange n T f M (Ioo a b ∪ Ioo c d)
  | four {a x y d e k g h : ℕ} {p q : Bool}
      (o : Eight 0 a x y d e k g h) (dn : d ≤ n) (kn : k ≤ n) (hn : h ≤ n)
      (l : Disjoint (Icc a d) M) (u : Disjoint (Icc e k) M) (v : Disjoint (Icc g h) M)
      (pat : Pattern4 (UsesArrow T f) p q a x y d e k g h) :
      Exchange n T f M (cutFour a x y d e k g h)

def Stalled (n : ℕ) (T : Row) (f : ℕ → ℕ) (M : Row) (ε : ℚ) (t m : ℕ) :=
  ∀ X, Exchange n T f M X → ¬ Cheap T f ε t m X 4

def canUse (H F : Row) (σ : ℕ → ℕ) (x : ℕ) :=
  x ∈ activeEnds H σ ∧ x ∉ F

def coupled (H F : Row) (σ : ℕ → ℕ) (x y : ℕ) :=
  canUse H F σ x ∧ canUse H F σ y ∧ σ x=y

lemma coupled.symm (s : Board n H σ) (c : coupled H F σ x y) : coupled H F σ y x :=
  ⟨c.2.1,c.1,by rw [← c.2.2,s.inv]⟩

structure Barrier (H : Row) (σ : ℕ → ℕ) (M F : Row) (ε : ℚ) (r m : ℕ) (u : ℚ) : Prop where
  cross : ∀ {a b c d}, a+r<b → b+r<c → c+r<d →
    Disjoint (Icc a b) M → Disjoint (Icc c d) M →
    coupled H F σ a c → coupled H F σ b d → #(Icc a b ∪ Icc c d) ≤ m →
    -u ≤ debt H σ ε (Icc a b ∪ Icc c d)
  quad : ∀ {a x y d e k g h p q}, Eight r a x y d e k g h →
    Disjoint (Icc a d) M → Disjoint (Icc e k) M → Disjoint (Icc g h) M →
    Pattern4 (coupled H F σ) p q a x y d e k g h →
    #(spanFour a x y d e k g h) ≤ m → -u ≤ debt H σ ε (spanFour a x y d e k g h)

lemma Pattern4.ends {R : ℕ → ℕ → Prop} {C : ℕ → Prop} (v : Pattern4 R p q a x y d e k g h)
    (hit : ∀ i j, R i j → C i ∧ C j) :
    C a ∧ C x ∧ C y ∧ C d ∧ C e ∧ C k ∧ C g ∧ C h := by
  have aux {i j} (z : R i j) := hit i j z
  cases p <;> cases q <;> simp [Pattern4,middleY,middleZ] at v <;>
    obtain ⟨⟨l,u⟩,s,t⟩ := v <;> have := aux l <;> have := aux u <;>
    have := aux s <;> have := aux t <;> tauto

lemma Pattern4.map {R S : ℕ → ℕ → Prop} (v : Pattern4 R p q a x y d e k g h)
    (l : ∀ i j, R i j → S (ρ i) (ρ j)) :
    Pattern4 S p q (ρ a) (ρ x) (ρ y) (ρ d) (ρ e) (ρ k) (ρ g) (ρ h) := by
  cases p <;> cases q <;> simp [Pattern4,middleY,middleZ] at v ⊢ <;>
    exact ⟨⟨l _ _ v.1.1,l _ _ v.1.2⟩,l _ _ v.2.1,l _ _ v.2.2⟩

lemma Decoded.use (s : Decoded n T f σ ρ r) (l : coupled (tokens T f) F σ a b) :
    UsesArrow T f (ρ a) (ρ b) := by
  rw [← l.2.2];exact s.link _ l.1.1

lemma Decoded.avoids (s : Decoded n T f σ ρ r)
    (u : canUse (tokens T f) (excluded T f M) σ x)
    (v : y ∈ activeEnds (tokens T f) σ) (d : Disjoint (Icc x y) (M.image (location T f))) :
    Disjoint (Icc (ρ x) (ρ y)) M := by
  apply disjoint_left.mpr
  intro i hi m
  obtain ⟨a,b⟩ := mem_Icc.mp hi
  rcases a.eq_or_lt with h|h
  · subst i
    apply u.2
    rcases s.corr.board.live.mp u.1 with l|l
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp l
      have o := head_pos (f:=f) hj
      obtain ⟨z,w,_⟩ := s.loc _ u.1
      have := (loc_mono _ _).lt_iff_lt.mp (z.trans_lt o.2)
      have := (loc_mono _ _).lt_iff_lt.mp (o.1.trans w)
      exact (excl_head hj _ _).mpr (by rwa [show f j=ρ (onHead T f j) by omega])
    obtain ⟨j,hj,e⟩ := mem_image.mp l
    have eq := s.corr.back _ hj
    rw [e,s.corr.board.inv] at eq
    subst x
    obtain ⟨z,w,_⟩ := s.loc _ u.1
    have := (loc_mono _ _).le_iff_le.mp z
    have := (loc_mono _ _).lt_iff_lt.mp w
    exact (excl_tail _ _ _ _).mpr (by rwa [show j=ρ (location T f j) by omega])
  have z := (s.loc _ u.1).2.1.trans_le ((loc_mono T f).monotone h)
  have w := ((loc_mono T f).monotone b).trans (s.loc _ v).1
  exact disjoint_left.mp d (mem_Icc.mpr ⟨z.le,w⟩) (mem_image_of_mem _ m)
end CycleLengths.Shorten
