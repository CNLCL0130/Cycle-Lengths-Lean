import CycleLengths.TrimZones
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {P R : Row} {big : ℕ → Row} {dest₀ : ℕ → ℕ} {dense : ℕ → Prop}

variable {K E : ℚ}
open scoped Classical
variable {G : Row} {C N Q : ℕ}
variable {O : Row} {Z₀ Q₁ : ℕ}


def Accounts (H : Row) (σ : ℕ → ℕ) (w : ℕ) (P S : Row) :=
  ∀ i ∈ activeEnds H σ, i ∈ P ∨ apart i (σ i) ≤ w ∨ i ∈ S

lemma Accounts.influx (l : Accounts H σ w P S) : Influx H σ w P S :=
  fun _ h => l _ (mem_union_left _ h)

lemma Accounts.shrink (l : Accounts H σ w P S) (R) : Accounts H σ w (P ∪ (S \ R)) R := by
  intro i hi
  by_cases t : i ∈ R
  · exact .inr (.inr t)
  rcases l _ hi with p|p|p
  · exact .inl (mem_union_left _ p)
  · exact .inr (.inl p)
  exact .inl (mem_union_right _ (mem_sdiff.mpr ⟨p,t⟩))

structure LongEnds (n N : ℕ) (H : Row) (σ : ℕ → ℕ) (M F D O : Row) : Prop where
  safe : ∀ i ∈ O, σ i ∈ O ∧ canUse H F σ i ∧ label n N i ≠ label n N (σ i)
  mark : ∀ i ∈ O, Disjoint (tileAt n N (label n N i)) M
  good : ∀ i ∈ O, i ∉ D

def middle (n N Q : ℕ) (H : Row) (σ : ℕ → ℕ) :=
  linkBand n N Q (activeEnds H σ) (fun i => apart i (σ i))

lemma Board.long (s : Board n H σ) (p : 0<N) (cut : n ≤ Q*w) (M F D : Row) :
    ∃ O P, LongEnds n N H σ M F D O ∧ Accounts H σ w P O ∧
      #P ≤ #(middle n N Q H σ)+2*(#F+#D+#M*unitWidth n N) := by
  let B := (activeEnds H σ).filter fun i => label n N i ≠ label n N (σ i)
  let U := F ∪ D ∪ markedTiles n N M
  let O := stripHigh B U σ
  have sub : O ⊆ B := filter_subset _ _
  have live (i) (h : i ∈ O) : i ∈ activeEnds H σ := (mem_filter.mp (sub h)).1
  have fresh (i) (h : i ∈ O) : i ∉ U := (mem_filter.mp h).2.1
  have safe (i) (h : i ∈ O) : σ i ∈ O := by
    have e := (mem_filter.mp (sub h)).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨s.flip (live _ h),by rw [s.inv];exact Ne.symm e⟩,
      (mem_filter.mp h).2.2,by rw [s.inv];exact fresh i h⟩
  refine ⟨O,middle n N Q H σ ∪ (B \ O),⟨?_,?_,?_⟩,?_,?_⟩
  · exact fun i h => ⟨safe _ h,⟨live _ h,fun k => fresh i h
      (mem_union_left _ (mem_union_left _ k))⟩,(mem_filter.mp (sub h)).2⟩
  · exact fun i h => unmarked (s.fits (live _ h)) (fun k => fresh i h (mem_union_right _ k))
  · exact fun i h k => fresh i h (mem_union_left _ (mem_union_right _ k))
  · intro i h
    by_cases k : i ∈ O
    · exact .inr (.inr k)
    by_cases e : label n N i=label n N (σ i)
    · by_cases u : apart i (σ i) ≤ w
      · exact .inr (.inl u)
      have l := nearby (Nat.zero_lt_of_lt (s.fits h)) p (s.fits h) (s.fits (s.flip h)) e
      have v := nearby (Nat.zero_lt_of_lt (s.fits h)) p (s.fits (s.flip h)) (s.fits h) e.symm
      have b : apart i (σ i) ≤ (n-1)/N := by unfold apart;omega
      exact .inl (mem_union_left _ (mem_filter.mpr ⟨h,cut.trans
        (Nat.mul_le_mul_left _ (le_of_not_ge u)),(Nat.mul_le_mul_left _ b).trans
          ((Nat.mul_div_le _ _).trans (Nat.sub_le _ _))⟩))
    exact .inl (mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,e⟩,k⟩))
  exact (card_union_le _ _).trans (Nat.add_le_add_left ((stripHigh_size s B U).trans
    (Nat.mul_le_mul_left _ ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (markedTiles_size p _ _))))) _)

theorem LongEnds.zone (l : LongEnds n N H σ M F D O) (s : Board n H σ)
    (p : 0<N) (t' : 0<t) (a : N ∣ t) (v : 4*unitWidth n N ≤ m) (r) :
    ∃ S ⊆ O, #(O \ S) ≤ 2*(t*r) ∧
      Zoning H σ M F r m S (label n t) (label n N) (patches n t M r) (patches n N M r) ∧
      ∀ i ∈ S, patches n t M r (label n t i) ⊆ tileAt n t (label n t i) ∧
        #(tileAt n t (label n t i) \ patches n t M r (label n t i)) ≤ 2*r := by
  let S := stripHigh O (tileMargins n t r) σ
  have sub : S ⊆ O := filter_subset _ _
  have flip (i) (h : i ∈ S) : σ i ∈ S := by
    obtain ⟨x,y,z⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(l.safe _ x).1,z,by rwa [s.inv]⟩
  have small := (Nat.mul_le_mul_left 4 (unit_decreases p (Nat.le_of_dvd t' a) n)).trans v
  refine ⟨S,sub,(stripHigh_size s O _).trans (Nat.mul_le_mul_left _ (tileMargins_size t' _ _)),
    ⟨fun _ h => ⟨flip _ h,(l.safe _ (sub h)).2⟩,?_,tile_patch t' small _ _,tile_patch p v _ _,
    tile_remote t' _ _ _,tile_remote p _ _ _⟩,?_⟩
  · intro i h
    have fit := s.fits (l.safe _ (sub h)).2.1.1
    have dis := l.mark _ (sub h)
    have k := sub_tile t' a n i
    exact ⟨mem_filter.mpr ⟨own_tile t fit,away_edge t' fit (mem_filter.mp h).2.1,dis.mono_left k⟩,
      buff_nested k dis r⟩
  intro i h
  exact ⟨buff_sub _ _ _,(buff_clear (tile_convex t' _ _)
    ((l.mark i (sub h)).mono_left (sub_tile t' a n i)) r).trans (by omega)⟩
end CycleLengths.Shorten
