import CycleLengths.Exchanges
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}

lemma Encloses.card (a : Encloses T f X Y d) : #X ≤ #Y := by
  have h := card_le_card a.sub
  rw [excl_size,width] at h
  omega

lemma Stalled.bound (v : Stalled n T f M ε t m)
    (s : Corresponds (n+1) T f σ) (ep : 0 ≤ ε) (eu : ε ≤ 1) (w : Exchange n T f M X)
    (a : Encloses T f X Y d) (b : d ≤ 8*(r+1)) (size : #Y ≤ m) :
    -((1+ε)*t+8+24*((r:ℚ)+1)) ≤ debt (tokens T f) σ ε Y := by
  have l := necessary ep (le_refl _) (a.card.trans size) (v _ w)
  have k := a.bound s ep eu
  have q : (d:ℚ) ≤ 8*((r:ℚ)+1) := by exact_mod_cast b
  linarith

lemma Decoded.eight (s : Decoded n T f σ ρ r)
    (pat : Pattern4 (coupled (tokens T f) F σ) p q a x y d e k g h)
    (o : Eight r a x y d e k g h) :
    Eight 0 (ρ a) (ρ x) (ρ y) (ρ d) (ρ e) (ρ k) (ρ g) (ρ h) ∧
      Encloses T f (cutFour (ρ a) (ρ x) (ρ y) (ρ d) (ρ e) (ρ k) (ρ g) (ρ h))
        (spanFour a x y d e k g h) (8*(r+1)) := by
  obtain ⟨i₁,i₂,i₃,i₄,i₅,i₆,i₇,i₈⟩ := pat.ends (C:=fun z => z ∈ activeEnds (tokens T f) σ)
    (fun _ _ z => ⟨z.1.1,z.2.1.1⟩)
  have i : min x y ∈ activeEnds (tokens T f) σ ∧ max x y ∈ activeEnds (tokens T f) σ := by
    rcases le_total x y with l|l
    · rw [min_eq_left l,max_eq_right l];exact ⟨i₂,i₃⟩
    rw [min_eq_right l,max_eq_left l];exact ⟨i₃,i₂⟩
  obtain ⟨⟨l,m,u⟩,v,w,z⟩ := o
  have t := s.lt i.1 i.2 m
  have eq : min (ρ x) (ρ y)=ρ (min x y) ∧ max (ρ x) (ρ y)=ρ (max x y) := by
    rcases le_total x y with b|b
    · rw [min_eq_left b,max_eq_right b] at t ⊢
      exact ⟨min_eq_left t.le,max_eq_right t.le⟩
    rw [min_eq_right b,max_eq_left b] at t ⊢
    exact ⟨min_eq_right t.le,max_eq_left t.le⟩
  constructor
  · refine ⟨?_,s.lt i₅ i₆ v,s.lt i₇ i₈ w,?_⟩
    · rw [eq.1,eq.2]
      exact ⟨s.lt i₁ i.1 l,t,s.lt i.2 i₄ u⟩
    rcases z with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨s.lt i₄ i₅ u,s.lt i₆ i₇ v⟩
    · exact .inr (.inl ⟨s.lt i₆ i₇ u,s.lt i₈ i₁ v⟩)
    exact .inr (.inr ⟨s.lt i₈ i₁ u,s.lt i₄ i₅ v⟩)
  unfold cutFour
  rw [eq.1,eq.2,show 8*(r+1)=2*(r+1)+2*(r+1)+2*(r+1)+2*(r+1) by omega]
  exact (((s.enclose i₁ i.1 l).union (s.enclose i.2 i₄ u)).union
    (s.enclose i₅ i₆ v)).union (s.enclose i₇ i₈ w)

theorem Stalled.barrier (v : Stalled n T f M ε t m)
    (s : Decoded (n+1) T f σ ρ r) (ep : 0 ≤ ε) (eu : ε ≤ 1) :
    Barrier (tokens T f) σ (M.image (location T f)) (excluded T f M) ε r m
      ((1+ε)*t+8+24*((r:ℚ)+1)) := by
  constructor
  · intro a b c d l w u k z p q size
    have a₁ := p.1.1
    have b₁ := q.1.1
    have c₁ := p.2.1.1
    have d₁ := q.2.1.1
    have h := (s.enclose a₁ b₁ l).union (s.enclose c₁ d₁ u)
    apply v.bound s.corr ep eu _ h (by omega) size
    exact .two (s.lt a₁ b₁ l) (s.lt b₁ c₁ w) (s.lt c₁ d₁ u)
      (Nat.le_of_lt_succ (s.loc _ d₁).2.2) (s.avoids p.1 b₁ k) (s.avoids p.2.1 d₁ z)
      (s.use p) (s.use q)
  intro a x y d e k g h p q o l j b pat size
  obtain ⟨m',u⟩ := s.eight pat o
  obtain ⟨a₁,_,_,d₁,e₁,k₁,g₁,h₁⟩ := pat.ends
    (C:=canUse (tokens T f) (excluded T f M) σ) (fun _ _ z => ⟨z.1,z.2.1⟩)
  apply v.bound s.corr ep eu _ u le_rfl size
  exact .four m' (Nat.le_of_lt_succ (s.loc _ d₁.1).2.2)
    (Nat.le_of_lt_succ (s.loc _ k₁.1).2.2) (Nat.le_of_lt_succ (s.loc _ h₁.1).2.2)
    (s.avoids a₁ d₁.1 l) (s.avoids e₁ k₁.1 j) (s.avoids g₁ h₁.1 b)
    (pat.map (fun _ _ z => s.use z))
end CycleLengths.Shorten
