import CycleLengths.Journey
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}

open Arrangement
variable {S D₀ Z P V W₀ : Row} {s : Stock} {r t δ u q₀ z : ℕ} {ε : ℚ}


lemma Journey.abandon (j : Journey n T f M P s ε t δ L E S z)
    (size : #T+#P ≤ n+1) (enough : n+1 ≤ 2*z) (ep : 0 ≤ ε) :
    Journey n T f M P s ε t δ L E ∅ z := by
  have c := j.state
  refine ⟨⟨c.path,c.arrows,c.sealed,c.centers,empty_subset _,⟨by simp,by simp⟩,
    by simp [Outlying],by simp,c.options⟩,j.length,j.cap,j.size,?_,j.stops⟩
  have h : (#T:ℚ)+#P ≤ 2*z := by exact_mod_cast size.trans enough
  linarith [mul_nonneg ep (Nat.cast_nonneg (α:=ℚ) z),
    Nat.cast_nonneg (α:=ℚ) (score ∅ P L),Nat.cast_nonneg (α:=ℚ) (width T f s.used),
    Nat.cast_nonneg (α:=ℚ) #s.allowed]

lemma stalled_empty (n f M ε t δ) : Stalled n ∅ f M ε t δ := by
  intro X h
  cases h with
  | two _ _ _ _ _ _ u _ => simp [UsesArrow] at u
  | four _ _ _ _ _ _ _ u => have v := u.2.1; simp [UsesArrow] at v

theorem Sound.stop (v : Sound n T f M s) (ar : Arrows (n+1) T f)
    (fit : M ⊆ range (n+1)) (l : P ⊆ range (n+1)) (dis : Disjoint T P)
    (sk : Skips T f) (ep : 0 ≤ ε) (tp : 0<t) (δ : ℕ) :
    ∃ L E S z, Journey n T f M P s ε t δ L E S z ∧
      Stalled (L.length-1) (placed L S) (retarget L f) (placed L (halo s)) ε t δ := by
  classical
  let A := (range (n+1)).filter (fun z => ∃ L E S, Journey n T f M P s ε t δ L E S z)
  have mem {L E S z} (j : Journey n T f M P s ε t δ L E S z) : z ∈ A := by
    have := j.length
    have := j.state.path.strip.long
    have := v.path.size
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),_,_,_,j⟩
  obtain ⟨z,h,g⟩ := exists_max_image A id ⟨0,mem (v.begin ar fit l dis ε t δ)⟩
  obtain ⟨L,E,S,j⟩ := (mem_filter.mp h).2
  by_cases lim : n+1 ≤ 2*z
  · have b := card_le_card (union_subset ar.sub l)
    rw [card_union_of_disjoint dis,card_range] at b
    exact ⟨_,_,_,_,j.abandon b lim ep,by rw [placed,image_empty];apply stalled_empty⟩
  refine ⟨_,_,_,_,j,?_⟩
  intro X q cheap
  obtain ⟨N,F,Y,w⟩ := j.advance sk dis (v.fixed.trans (halo_sub s)) (by omega) q cheap
  have h : z+#X ≤ z := g _ (mem w)
  have := cheap.1
  omega

lemma Journey.bounds (j : Journey n T f M P s ε t δ L E S z)
    (v : Sound n T f M s) (hd : 8 ≤ d) (a : d*width T f s.used ≤ n+1)
    (b : 8*δ ≤ n+1) :
    n+1 ≤ 4*L.length ∧ L.length+z ≤ n+1 ∧ d*(n+1-(L.length+z)) ≤ n+1 := by
  have h := j.length
  have k := v.path.size
  have l := j.cap
  have p := (Nat.mul_le_mul_left d (v.bound v.current).1).trans a
  have := (Nat.mul_le_mul_right _ hd).trans p
  rw [show n+1-(L.length+z)=#(dropped n s.row) by omega]
  exact ⟨by omega,by omega,p⟩
end CycleLengths.Shorten
