import CycleLengths.ActiveEnds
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

abbrev tileAt (n t a : ℕ) := Mesh.block n (label n t) a

lemma solid_interval (t : Interval X) : Solid X := by
  obtain ⟨a,b,rfl⟩ := t
  intro x hx y hy i hi
  rw [mem_Ico] at hx hy ⊢
  rw [mem_Icc] at hi
  omega

lemma interval_solid (s : Solid X) : Interval X := by
  rcases X.eq_empty_or_nonempty with h|h
  · exact ⟨0,0,by simp [h]⟩
  have eq : X=Icc (X.min' h) (X.max' h) := Subset.antisymm
    (fun _ m => mem_Icc.mpr ⟨X.min'_le _ m,X.le_max' _ m⟩)
    (s _ (X.min'_mem h) _ (X.max'_mem h))
  rw [eq];exact inclusive _ _

lemma indexedAt (fit : S ⊆ range n) (t a) : Indexed (tileAt n t a) S (label n t) a :=
  fun _ h => ⟨fun m => (mem_filter.mp m).2,fun l => mem_filter.mpr ⟨fit h,l⟩⟩

lemma tile_solid (hn : 0<n) (p : 0<t) (l : a<t) : Solid (tileAt n t a) :=
  solid_interval ⟨_,_,block_eq hn p l⟩

lemma tile_small (p : 0<t) (a n) : #(tileAt n t a) ≤ unitWidth n t := by
  let X := tileAt n t a
  rcases X.eq_empty_or_nonempty with z|z
  · change #X ≤ _
    rw [z,card_empty];omega
  let i := X.min' z
  have u : i ∈ X := X.min'_mem z
  have sub : X ⊆ Ico i (i+unitWidth n t) := by
    intro j hj
    have k := nearby (Nat.zero_lt_of_lt (mem_range.mp (mem_filter.mp u).1)) p
      (mem_range.mp (mem_filter.mp u).1) (mem_range.mp (mem_filter.mp hj).1)
      ((mem_filter.mp u).2.trans (mem_filter.mp hj).2.symm)
    exact mem_Ico.mpr ⟨X.min'_le _ hj,by unfold unitWidth;omega⟩
  exact (card_le_card sub).trans (by rw [Nat.card_Ico];omega)

lemma Zoning.fits (z : Zoning H σ M F r m S tag dest₀ pieces big) (s : Board n H σ) :
    S ⊆ range n := fun _ i => mem_range.mpr (s.fits (z.safe _ i).2.1.1)

structure TestsOK (n N t C Z₀ Q Q₁ L r w b d h : ℕ) (u v : ℚ) : Prop where
  mesh : 0<t
  line : 2*t ≤ n
  colors : 0<N
  fine : 0<Q
  reach : unitWidth n Q+h ≤ w
  min : 0<h
  cutoff : n ≤ Q₁*h
  side : 2*sideLoss N C Q r h ≤ d
  factor : unitWidth n t ≤ Z₀*d
  quota : ∀ a<t, Quota (tileAt n t a) L C r w b d u v

noncomputable def selected (n N t C Q r d h : ℕ) (S P : Row) (σ dest₀ : ℕ → ℕ) :=
  stripHigh S (inactive n t C (sideLoss N C Q r h) d S P σ dest₀) σ

lemma TestsOK.inspect (test : TestsOK n N t C Z₀ Q Q₁ L r w b d h u v)
    (z : Zoning H σ M F r m S (label n t) (label n N) pieces big) (s : Board n H σ)
    (orig : S ⊆ O) (gap : 2*C*#(O \ S) ≤ h)
    (f : Fine n t (2*C) Q₁ (pigment H O σ (label n N) N) P)
    (j : i ∈ selected n N t C Q r d h S P σ (label n N)) (e : label n t i=a) :
    ∃ G, Survey H S (selected n N t C Q r d h S P σ (label n N)) (tileAt n t a) G
      σ (label n t) (label n N) a N L C r w b d u v := by
  let R := selected n N t C Q r d h S P σ (label n N)
  let X := tileAt n t a
  have hn : 0<n := by have := test.line;have := test.mesh;omega
  have sub : R ⊆ S := filter_subset _ _
  have fit := z.fits s
  have l : a<t := e ▸ label_bound test.mesh (mem_range.mp (fit (sub j)))
  have q := test.quota a l
  have index := indexedAt fit t a
  have x : i ∈ X := (index _ (sub j)).mpr e
  have sol := tile_solid hn test.mesh l
  have good {j} (k : j ∈ R) (v : label n t j=a) :
      fitColor X P σ (label n N) S C (sideLoss N C Q r h) d j := by
    have a' := (mem_filter.mp k).2.1
    by_contra y
    exact a' (mem_filter.mpr ⟨sub k,by rw [v];exact y⟩)
  have hh := local_colors q.pos test.min test.cutoff f
    (mem_insert_self _ _) (Subset.refl H) (by simp) a
  have cc (c) (k : c<N) : Disciplined X (paint S σ (label n N) c) (X \ P) h (1/C) := by
    obtain ⟨b,y⟩ := paint_sub orig σ (label n N) c
    exact local_colors q.pos test.min test.cutoff f
      (mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr k))) b
      ((Nat.mul_le_mul_left _ (card_le_card y)).trans gap) a
  obtain ⟨G,_,l',sample⟩ := s.sample (r:=r) q.pos test.fine test.reach
    (card_pos.mpr ⟨_,x⟩) (filter_subset _ _) sol
    (fun _ _ _ h => (z.to_color index h).2.2.1.1) (fun _ _ _ h => z.tint index h) hh cc
  refine ⟨G,sub,index,sol,q,l'.trans (good j e).1,sample,?_⟩
  rintro c ⟨y,p,g,rfl⟩
  exact ⟨label_bound test.colors (mem_range.mp (fit (z.safe _ (sub p)).1)),(good p g).2⟩
end CycleLengths.Shorten
