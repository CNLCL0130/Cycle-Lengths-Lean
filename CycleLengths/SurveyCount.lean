import CycleLengths.ColorQuota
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


lemma DenseSide.mono (d : DenseSide H ε L v S) (s : A ⊆ S) :
    DenseSide H ε L v A := fun _ i _ j => d _ (s i) _ (s j)

lemma Survey.mixed (q : Survey H S R X G σ tag dest₀ a N L C r w b d u v)
    (z : Zoning H σ M F r m S tag dest₀ pieces big) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (ep : 0 ≤ ε) (small : ε ≤ 1)
    (l : seen R σ tag dest₀ a c) (t : seen R σ tag dest₀ a e) (ne : c ≠ e)
    (p : DenseSide H ε L v (part S dest₀ c))
    (trim : pieces a ⊆ X) (count : pieces a ∩ B ⊆ X ∩ paint S σ dest₀ c)
    (bal : (#(pieces a):ℚ) ≤ L*balance H (pieces a)+v)
    (err : 6*L*(1/(C:ℚ))*#X+2*L*(#(X \ pieces a):ℚ) ≤ E) :
    Contributes H B L (2*L) v E (pieces a) := by
  let A := X ∩ paint S σ dest₀ c
  let U := A ∩ G
  obtain ⟨i,g⟩ := q.occurs l
  obtain ⟨j,k⟩ := q.occurs t
  have sub : U ⊆ A := inter_subset_left
  have f := z.color_far q.index g
  have aim (x) (h : x ∈ U) := z.to_color q.index (sub h)
  have pr : Protected H σ ε w u U :=
    o.protect s ep small (z.fine _) (z.coarse _) (z.coarse _) f (z.color_far q.index k)
      (z.far _ _ ne) (fun _ m => z.to_color q.index m) aim q.quota.short
      (fun _ m => (q.supply t).flank (mem_inter.mp m).2)
  have loss : #((X ∩ paint S σ dest₀ c) \ U) ≤ d := by
    refine (card_le_card ?_).trans q.lost
    intro i hi
    obtain ⟨v,k⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_inter.mp v).1,fun m => k (mem_inter.mpr ⟨v,m⟩)⟩
  apply pr.mixed s ep (fun _ h => (aim _ h).2.2.1.1)
    ((z.targets p X).mono (image_subset_image sub)) _ q.solid (Subset.trans sub inter_subset_left)
    (q.quota.many (q.active _ l).2 q.lost).2 loss
    (q.stats.head.sub inter_subset_right)
    ((q.stats.color _ (q.active _ l).1).sub inter_subset_right)
    (q.quota.charge (q.active _ l).2) trim count bal err
  intro x hx y hy
  exact f.dis.mono ((z.fine _).convex _ (aim _ hx).1 _ (aim _ hy).1)
    (band_sub (z.coarse _).convex (aim _ hx).2.1 (aim _ hy).2.1)

lemma offending_other (ha : a ∈ offending R σ tag dest₀ dense)
    (_h : seen R σ tag dest₀ a c) (t : dense c) :
    ∃ e, seen R σ tag dest₀ a e ∧ c ≠ e := by
  by_contra! b
  obtain ⟨i,m,rfl⟩ := mem_image.mp ha
  obtain ⟨l,y⟩ := mem_filter.mp m
  have k := b _ ⟨i,l,rfl,rfl⟩
  exact y.2 ⟨k ▸ t,fun j u f => (b _ ⟨j,u,f,rfl⟩).symm.trans k⟩

theorem Survey.pay (q : Survey H S R X G σ tag dest₀ a N L C r w b d u v)
    (z : Zoning H σ M F r m S tag dest₀ pieces big) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (ep : 0 ≤ ε) (small : ε ≤ 1)
    (den : ∀ c, dense c → DenseSide H ε L v (part S dest₀ c))
    (ha : a ∈ offending R σ tag dest₀ dense)
    (trim : pieces a ⊆ X) (bal : (#(pieces a):ℚ) ≤ L*balance H (pieces a)+v)
    (err : 6*L*(1/(C:ℚ))*#X+2*L*(#(X \ pieces a):ℚ) ≤ E) (ve : 2*v ≤ E) :
    Contributes H (entersD R σ dest₀ dense) L (2*L) v E (pieces a) := by
  rcases (pieces a ∩ entersD R σ dest₀ dense).eq_empty_or_nonempty with h|⟨i,hi⟩
  · exact contribute_zero bal ve (disjoint_iff_inter_eq_empty.mpr h)
  obtain ⟨m,u⟩ := mem_inter.mp hi
  obtain ⟨t,j⟩ := mem_filter.mp u
  have g : seen R σ tag dest₀ a (dest₀ (σ i)) := ⟨i,t,z.unique (q.sub t) m,rfl⟩
  obtain ⟨e,w,x⟩ := offending_other ha g j
  refine q.mixed z s o ep small g w x (den _ j) trim ?_ bal err
  intro y hy
  obtain ⟨b,h⟩ := mem_inter.mp hy
  obtain ⟨l,k⟩ := mem_filter.mp h
  have f : seen R σ tag dest₀ a (dest₀ (σ y)) := ⟨y,l,z.unique (q.sub l) b,rfl⟩
  exact mem_inter.mpr ⟨trim b,mem_filter.mpr
    ⟨q.sub l,q.single z s o ep f g (den _ k) (den _ j)⟩⟩
end CycleLengths.Shorten
