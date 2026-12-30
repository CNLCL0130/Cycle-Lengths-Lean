import CycleLengths.InspectCells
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


lemma TestsOK.selection (test : TestsOK n N t C Z₀ Q Q₁ L r w b d h u v)
    (z : Zoning H σ M F r m S (label n t) (label n N) pieces big) (s : Board n H σ)
    (P) :
    let R := selected n N t C Q r d h S P σ (label n N)
    R ⊆ S ∧ Zoning H σ M F r m R (label n t) (label n N) pieces big ∧
      C*#(S \ R) ≤ 8*N*n+4*C*Z₀*#P := by
  intro R
  have fit := z.fits s
  have sub : R ⊆ S := filter_subset _ _
  refine ⟨sub,z.sub sub ?_,?_⟩
  · intro i hi
    obtain ⟨a,b,c⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(z.safe _ a).1,c,by rwa [s.inv]⟩
  have hn : 0<n := by have := test.line;have := test.mesh;omega
  let D := inactive n t C (sideLoss N C Q r h) d S P σ (label n N)
  have k : C*#D ≤ 4*N*n+2*C*Z₀*#P := inactive_count hn test.mesh test.side fit
    (fun _ i => label_bound test.colors (mem_range.mp (fit (z.safe _ i).1)))
    (fun _ _ => (tile_small test.mesh _ _).trans test.factor)
  have b := Nat.mul_le_mul_left C (stripHigh_size s S D)
  change C*#(S \ R) ≤ _ at b
  linarith

def SparseSide (H : Row) (L : ℕ) (v : ℚ) (Y S : Row) :=
  ∀ I ⊆ Y, Interval I → (I ∩ S).Nonempty → (#I:ℚ) ≤ L*balance H I+v

lemma label_count (p : 0<t) (fit : S ⊆ range n) : #(S.image (label n t)) ≤ t := by
  apply le_trans _ (card_range t).le
  exact card_le_card (image_subset_iff.mpr fun _ h => mem_range.mpr (label_bound p (mem_range.mp (fit h))))

lemma offending_count (R σ tag dest₀ dense) : #(offending R σ tag dest₀ dense) ≤ #(R.image tag) :=
  card_le_card (image_subset_image (filter_subset _ _))

structure Classified (H S : Row) (dest₀ : ℕ → ℕ) (big : ℕ → Row)
    (dense : ℕ → Prop) (ε : ℚ) (L : ℕ) (v : ℚ) : Prop where
  rich : ∀ c, dense c → DenseSide H ε L v (part S dest₀ c)
  poor : ∀ c, ¬dense c → SparseSide H L v (big c) (part S dest₀ c)

lemma Classified.shrink (a : Classified H S dest₀ big dense ε L v) (l : R ⊆ S) :
    Classified H R dest₀ big dense ε L v := by
  have t (c) : part R dest₀ c ⊆ part S dest₀ c := filter_subset_filter _ l
  refine ⟨fun _ m => (a.rich _ m).mono (t _),?_⟩
  intro c k I i v h
  exact a.poor _ k I i v (h.mono (inter_subset_inter (Subset.refl _) (t _)))

lemma TestsOK.all_pay (test : TestsOK n N t C Z₀ Q Q₁ L r w b d h u v)
    (z : Zoning H σ M F r m S (label n t) (label n N) pieces big) (s : Board n H σ)
    (orig : S ⊆ O) (gap : 2*C*#(O \ S) ≤ h)
    (f : Fine n t (2*C) Q₁ (pigment H O σ (label n N) N) P)
    (o : Barrier H σ M F ε r m u) (ep : 0 ≤ ε) (small : ε ≤ 1)
    (cl : Classified H S (label n N) big dense ε L v)
    (trim : ∀ i ∈ S, pieces (label n t i) ⊆ tileAt n t (label n t i) ∧
      #(tileAt n t (label n t i) \ pieces (label n t i)) ≤ 2*r)
    (err : 6*L*(1/(C:ℚ))*unitWidth n t+2*L*(2*(r:ℚ)) ≤ E) (ve : 2*v ≤ E) :
    let R := selected n N t C Q r d h S P σ (label n N)
    ∀ a ∈ offending R σ (label n t) (label n N) dense,
      Contributes H (entersD R σ (label n N) dense) L (2*L) v E (pieces a) := by
  intro R a ha
  obtain ⟨i,m,rfl⟩ := mem_image.mp ha
  obtain ⟨hi,y⟩ := mem_filter.mp m
  have l : i ∈ S := (mem_filter.mp hi).1
  obtain ⟨G,q⟩ := test.inspect z s orig gap f hi rfl
  have b := z.home i l
  obtain ⟨g,k⟩ := trim i l
  apply q.pay z s o ep small cl.rich ha g _ _ ve
  · exact cl.poor _ y.1 _ b.2 (interval_solid (z.fine _).convex)
      ⟨_,mem_inter.mpr ⟨b.1,mem_filter.mpr ⟨l,rfl⟩⟩⟩
  apply le_trans _ err
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (tile_small test.mesh _ _)) (mul_nonneg (by positivity) (div_nonneg zero_le_one (Nat.cast_nonneg _))))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast k) (by positivity))
end CycleLengths.Shorten
