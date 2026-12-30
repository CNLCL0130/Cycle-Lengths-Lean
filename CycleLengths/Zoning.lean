import CycleLengths.Roles
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {P R : Row} {big : ℕ → Row} {dest₀ : ℕ → ℕ} {dense : ℕ → Prop}

structure Zoning (H : Row) (σ : ℕ → ℕ) (M F : Row) (r m : ℕ) (S : Row)
    (tag dest₀ : ℕ → ℕ) (pieces big : ℕ → Row) : Prop where
  safe : ∀ i ∈ S, σ i ∈ S ∧ canUse H F σ i ∧ dest₀ i ≠ dest₀ (σ i)
  home : ∀ i ∈ S, i ∈ pieces (tag i) ∧ pieces (tag i) ⊆ big (dest₀ i)
  fine : ∀ a, Patch M m (pieces a)
  coarse : ∀ c, Patch M m (big c)
  sep : ∀ a c, a ≠ c → remote r (pieces a) (pieces c)
  far : ∀ a c, a ≠ c → remote r (big a) (big c)

def Influx (H : Row) (σ : ℕ → ℕ) (w : ℕ) (P S : Row) :=
  ∀ i ∈ H, i ∈ P ∨ apart i (σ i) ≤ w ∨ i ∈ S

lemma Zoning.sub (z : Zoning H σ M F r m S tag dest₀ pieces big)
    (s : R ⊆ S) (flip : ∀ i ∈ R, σ i ∈ R) : Zoning H σ M F r m R tag dest₀ pieces big :=
  ⟨fun _ h => ⟨flip _ h,(z.safe _ (s h)).2⟩,fun _ h => z.home _ (s h),z.fine,z.coarse,z.sep,z.far⟩

lemma Zoning.top (z : Zoning H σ M F r m S tag dest₀ pieces big) (h : i ∈ S) :
    i ∈ big (dest₀ i) := (z.home _ h).2 (z.home _ h).1

lemma Zoning.unique (z : Zoning H σ M F r m S tag dest₀ pieces big)
    (h : i ∈ S) (l : i ∈ pieces a) : tag i=a := by
  by_contra e
  exact disjoint_left.mp (z.sep _ _ e).dis (z.home _ h).1 l

lemma Zoning.align (z : Zoning H σ M F r m S tag dest₀ pieces big)
    (h : i ∈ S) (k : j ∈ S) (e : tag i=tag j) : dest₀ i=dest₀ j := by
  by_contra d
  have l := (z.home _ h).1
  rw [e] at l
  exact disjoint_left.mp (z.far _ _ d).dis (z.top h) ((z.home _ k).2 l)

lemma Zoning.cast (z : Zoning H σ M F r m S tag dest₀ pieces big)
    (h : i ∈ S) (s : tag i=a) (t : dest₀ (σ i)=c) : castsTo H F σ (pieces a) (big c) i := by
  subst a c
  have g := (z.safe i h).1
  exact ⟨(z.home _ h).1,z.top g,(z.safe _ h).2.1,(z.safe _ g).2.1,rfl⟩

lemma Zoning.solo (z : Zoning H σ M F r m S tag dest₀ pieces big) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (i : Influx H σ w P S)
    (d : DenseSide H ε L v (part S dest₀ c))
    (same : ∀ x ∈ part S tag a, dest₀ (σ x)=c) :
    Solo H σ P (part S tag a) ε r w L u v := by
  have tgt (x) (h : x ∈ part S tag a) : σ x ∈ part S dest₀ c :=
    mem_filter.mpr ⟨(z.safe x (mem_filter.mp h).1).1,same x h⟩
  have hit (x) (h : x ∈ part S tag a) := z.cast (mem_filter.mp h).1 (mem_filter.mp h).2 (same x h)
  have far (x) (h : x ∈ part S tag a) : remote r (pieces a) (big c) := by
    obtain ⟨u,e⟩ := mem_filter.mp h
    have t := (z.safe x u).2.2
    rw [same x h] at t
    have b := (z.home x u).2
    rw [e] at b
    exact (z.far _ _ t).sub b (Subset.refl _)
  refine ⟨?_,?_,fun _ h _ k => d _ (tgt _ h) _ (tgt _ k),
    fun x h y k => o.rise s (z.fine _) (z.coarse _) (far x h) (hit x h) (hit y k)⟩
  · intro x h y k
    exact (far x h).dis.mono ((z.fine _).convex _ (hit _ h).1 _ (hit _ k).1)
      (band_sub (z.coarse _).convex (hit _ h).2.1 (hit _ k).2.1)
  intro x h y k j e
  obtain ⟨m,out⟩ := mem_filter.mp e
  obtain ⟨t,g⟩ := mem_inter.mp m
  rcases i _ g with w|w|w
  · exact .inr (.inl w)
  · exact .inr (.inr (near_if_short t out w))
  exact .inl (mem_filter.mpr ⟨w,z.unique w
    ((z.fine _).convex _ (hit _ h).1 _ (hit _ k).1 t)⟩)

def Routed (S : Row) (σ tag dest₀ : ℕ → ℕ) (dense : ℕ → Prop) :=
  ∀ i ∈ S, ¬dense (dest₀ i) → dense (dest₀ (σ i)) ∧
    ∀ j ∈ S, tag j=tag i → dest₀ (σ j)=dest₀ (σ i)

lemma Zoning.roles (z : Zoning H σ M F r m S tag dest₀ pieces big) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (l : Influx H σ w P S)
    (good : ∀ c, dense c → DenseSide H ε L v (part S dest₀ c))
    (p : Routed S σ tag dest₀ dense) : Roles H σ M F ε r m w L u v P S tag pieces := by
  refine ⟨fun _ h => (z.home _ h).1,?_,z.fine,z.sep,?_⟩
  · intro i hi
    obtain ⟨a,b,c⟩ := z.safe _ hi
    exact ⟨a,b,fun e => c (z.align hi a e)⟩
  intro a
  rcases (part S tag a).eq_empty_or_nonempty with k|⟨i,h⟩
  · exact .inl (by simp [k,DenseSide])
  obtain ⟨b,rfl⟩ := mem_filter.mp h
  by_cases m : dense (dest₀ i)
  · have inside' {j} (e : j ∈ part S tag (tag i)) : j ∈ part S dest₀ (dest₀ i) :=
      mem_filter.mpr ⟨(mem_filter.mp e).1,z.align (mem_filter.mp e).1 b (mem_filter.mp e).2⟩
    exact .inl fun _ x _ y => good _ m _ (inside' x) _ (inside' y)
  obtain ⟨d,t⟩ := p i b m
  exact .inr (z.solo s o l (good _ d) (fun _ e => t _ (mem_filter.mp e).1 (mem_filter.mp e).2))
end CycleLengths.Shorten
