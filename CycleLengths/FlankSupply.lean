import CycleLengths.Availability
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


lemma label_bound (p : 0<Q) (l : i<n) : label n Q i < Q :=
  (label_lt (by omega) p l (le_refl Q)).mpr (by simp)

lemma label_dist (p : 0<Q) (l : i<n) (k : j<n) (e : label n Q i=label n Q j) :
    apart i j ≤ unitWidth n Q := by
  have x := nearby (by omega) p l k e
  have y := nearby (by omega) p k l e.symm
  unfold unitWidth apart
  omega

def Bordered (A : Row) (σ : ℕ → ℕ) (r w h i : ℕ) :=
  ∀ x : ℕ, x ≤ i → i ≤ x+h → ∃ a b, Bracket A σ r w x (σ i) a b

lemma buffered.border (s : buffered R σ (r+h) (2*r+h+1) i) (p : R ⊆ A)
    (width : ∀ j ∈ R, apart j i+h ≤ w ∧ apart (σ j) (σ i) ≤ w) :
    Bordered A σ r w h i := by
  intro x l t
  obtain ⟨a,c,u,v⟩ := s.1
  obtain ⟨d,b,y,z⟩ := s.2
  have m := u.sep
  have g := y.sep
  have e := y.far
  have left := (width _ u.left).1
  have right (j) (t : j ∈ R) (f : i+(r+h) < j) (k : r<apart (σ a) (σ j)) :
      Bracket A σ r w x (σ i) a j := by
    have h' := (width _ t).1
    exact ⟨p u.left,p t,by omega,by omega,by unfold apart at left;omega,by unfold apart at h';omega,
      k,(width _ u.left).2,(width _ t).2⟩
  by_cases k : r < apart (σ a) (σ d)
  · exact ⟨_,_,right _ y.left z k⟩
  exact ⟨_,_,right _ y.right (by omega) (by unfold apart at *;omega)⟩

def fringeCost (Q r h : ℕ) := Q^2*(12*(2*r+h+1))

theorem Board.border (s : Board n H σ) (p : 0<Q)
    (live : A ⊆ activeEnds H σ) (outer : ∀ i ∈ A, σ i ∉ A)
    (width : unitWidth n Q+h ≤ w) :
    ∃ U : Row, #U ≤ fringeCost Q r h ∧ ∀ i ∈ A, i ∉ U → Bordered A σ r w h i := by
  let tag := label n Q
  let T := range Q ×ˢ range Q
  have aux (v : ℕ × ℕ) : ∃ U : Row, #U ≤ 12*(2*r+h+1) ∧
      ∀ i ∈ channel A σ tag v.1 v.2, i ∉ U → Bordered A σ r w h i := by
    let J := channel A σ tag v.1 v.2
    have sub : J ⊆ A := filter_subset _ _
    obtain ⟨U,_,k,q⟩ := fringe (r:=r+h) (b:=2*r+h+1) s (Subset.trans sub live)
      (fun _ m y => outer _ (sub m) (sub y)) (by omega)
    refine ⟨_,k,?_⟩
    intro i hi v'
    apply (q _ hi v').border sub
    intro j hj
    obtain ⟨a,b,c⟩ := channel_mem.mp hi
    obtain ⟨d,e,f⟩ := channel_mem.mp hj
    have fit := s.fits (live d)
    have fit' := s.fits (live a)
    have l := label_dist p fit fit' (e.trans b.symm)
    have k := label_dist p (s.fits (s.flip (live d))) (s.fits (s.flip (live a))) (f.trans c.symm)
    constructor <;> omega
  choose U small g using aux
  refine ⟨T.biUnion U,?_,?_⟩
  · have t : #T=Q^2 := by simp [T,pow_two]
    rw [fringeCost,← t]
    exact card_biUnion_le_card_mul _ _ _ (fun _ _ => small _)
  intro i hi l
  have k : (tag i,tag (σ i)) ∈ T := mem_product.mpr
    ⟨mem_range.mpr (label_bound p (s.fits (live hi))),
      mem_range.mpr (label_bound p (s.fits (s.flip (live hi))))⟩
  exact g (tag i,tag (σ i)) i (channel_mem.mpr ⟨hi,rfl,rfl⟩) (fun m => l (mem_biUnion.mpr ⟨_,k,m⟩))
end CycleLengths.Shorten
