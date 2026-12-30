import CycleLengths.ExactDebt
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M : Row} {f σ : ℕ → ℕ} {n r i j x y z a b c d : ℕ}
    {ε η u v : ℚ}

variable {ρ : ℕ → ℕ}

structure Decoded (n : ℕ) (T : Row) (f σ ρ : ℕ → ℕ) (r : ℕ) : Prop where
  corr : Corresponds n T f σ
  cap : ∀ x, #(heads T f {x}) ≤ r
  loc : ∀ x ∈ activeEnds (tokens T f) σ, location T f (ρ x) ≤ x ∧ x<location T f (ρ x+1) ∧ ρ x<n
  link : ∀ x ∈ activeEnds (tokens T f) σ, UsesArrow T f (ρ x) (ρ (σ x))

theorem Corresponds.decode (s : Corresponds n T f σ) (cap : ∀ x, #(heads T f {x}) ≤ r) :
    ∃ ρ, Decoded n T f σ ρ r := by
  classical
  have ready (x) (h : x ∈ activeEnds (tokens T f) σ) :
      ∃ j, location T f j ≤ x ∧ x<location T f (j+1) ∧ j<n := by
    rcases s.board.live.mp h with l|l
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp l
      have v := head_pos (f:=f) hi
      exact ⟨_,v.1.le,v.2,s.arrows.fit _ hi⟩
    obtain ⟨i,hi,e⟩ := mem_image.mp l
    have z := s.back _ hi
    rw [e,s.board.inv] at z
    rw [z]
    exact ⟨i,le_rfl,loc_mono _ _ (Nat.lt_succ_self _),mem_range.mp (s.arrows.sub hi)⟩
  choose! ρ g using ready
  have unique (x) (h : x ∈ activeEnds (tokens T f) σ) (j) (l : location T f j ≤ x)
      (u : x<location T f (j+1)) : ρ x=j := by
    obtain ⟨a,b,_⟩ := g _ h
    have := (loc_mono _ _).lt_iff_lt.mp (a.trans_lt u)
    have := (loc_mono _ _).lt_iff_lt.mp (l.trans_lt b)
    omega
  have read (i) (hi : i ∈ T) : ρ (location T f i)=i ∧ ρ (onHead T f i)=f i := by
    have k : onHead T f i ∈ activeEnds (tokens T f) σ :=
      s.board.live.mpr (.inl (mem_image_of_mem _ hi))
    have w := s.board.flip k
    rw [s.back _ hi] at w
    have b := head_pos (f:=f) hi
    exact ⟨unique _ w i le_rfl (loc_mono _ _ (Nat.lt_succ_self _)),unique _ k _ b.1.le b.2⟩
  refine ⟨ρ,s,cap,g,?_⟩
  intro x hx
  rcases s.board.live.mp hx with l|l
  · obtain ⟨i,h,rfl⟩ := mem_image.mp l
    rw [s.back _ h,(read i h).1,(read i h).2]
    exact ⟨i,h,edge_symm _ _⟩
  obtain ⟨i,h,e⟩ := mem_image.mp l
  have z := s.back _ h
  rw [e,s.board.inv] at z
  rw [← e,z,(read i h).1,(read i h).2]
  exact ⟨i,h,rfl⟩

lemma Decoded.bound (s : Decoded n T f σ ρ r) (h : x ∈ activeEnds (tokens T f) σ) :
    location T f (ρ x) ≤ x ∧ x ≤ location T f (ρ x)+r := by
  obtain ⟨l,u,_⟩ := s.loc _ h
  rw [head_step] at u
  have := s.cap (ρ x)
  omega

lemma Decoded.lt (s : Decoded n T f σ ρ r) (l : x ∈ activeEnds (tokens T f) σ)
    (u : y ∈ activeEnds (tokens T f) σ) (gap : x+r<y) : ρ x<ρ y :=
  (loc_mono T f).lt_iff_lt.mp (by have := s.bound l;have := s.bound u;omega)

structure Encloses (T : Row) (f : ℕ → ℕ) (X Y : Row) (d : ℕ) : Prop where
  sub : excluded T f X ⊆ Y
  loss : #(Y \ excluded T f X) ≤ d

lemma Encloses.union (a : Encloses T f X Y i) (b : Encloses T f W Z j) :
    Encloses T f (X ∪ W) (Y ∪ Z) (i+j) := by
  constructor
  · rw [excl_union];exact union_subset_union a.sub b.sub
  rw [excl_union]
  have h : (Y ∪ Z) \ (excluded T f X ∪ excluded T f W) ⊆
      (Y \ excluded T f X) ∪ (Z \ excluded T f W) := by
    intro i hi;simp only [mem_sdiff,mem_union] at hi ⊢;tauto
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add a.loss b.loss))

lemma Decoded.enclose (s : Decoded n T f σ ρ r) (l : x ∈ activeEnds (tokens T f) σ)
    (u : y ∈ activeEnds (tokens T f) σ) (g : x+r<y) :
    Encloses T f (Ioo (ρ x) (ρ y)) (Icc x y) (2*(r+1)) := by
  have lt := s.lt l u g
  obtain ⟨a,b,_⟩ := s.loc _ l
  obtain ⟨c,d,k⟩ := s.loc _ u
  have t := s.bound u
  have m := s.cap (ρ x)
  rw [head_step] at b
  have eq : excluded T f (Ioo (ρ x) (ρ y))=Ico (location T f (ρ x+1)) (location T f (ρ y)) := by
    rw [show Ioo (ρ x) (ρ y)=Ico (ρ x+1) (ρ y) by ext; simp only [mem_Ioo,mem_Ico];omega]
    exact s.corr.arrows.stretched k.le _
  have sub : excluded T f (Ioo (ρ x) (ρ y)) ⊆ Icc x y := by
    rw [eq,head_step]
    intro j h
    rw [mem_Ico] at h
    exact mem_Icc.mpr (by omega)
  refine ⟨sub,?_⟩
  have w := card_sdiff_add_card_eq_card sub
  rw [eq,Nat.card_Ico,Nat.card_Icc,head_step] at w
  rw [eq,head_step]
  omega

lemma Encloses.bound (v : Encloses T f X Y d) (s : Corresponds n T f σ)
    (ep : 0 ≤ ε) (small : ε ≤ 1) :
    delta T f ε X ≤ debt (tokens T f) σ ε Y+3*d := by
  have a := s.board.debt_extra ep small (excluded T f X) Y
  rw [s.exact,sdiff_eq_empty_iff_subset.mpr v.sub,card_empty,Nat.cast_zero,add_zero] at a
  have h : (#(Y \ excluded T f X):ℚ) ≤ d := Nat.cast_le.mpr v.loss
  linarith
end CycleLengths.Shorten
