import CycleLengths.AvailableMoves
namespace CycleLengths.Shorten
open Finset Mesh
variable {n i j k w r p q d : ℕ} {s t : Stock} {T M U H S W D F A B Z E : Row}
    {f X Y : ℕ → ℕ}

lemma ticks_last (hn : 0<q) (n : ℕ) : n ∈ ticks n q := by
  refine mem_image.mpr ⟨0,mem_range.mpr hn,?_⟩
  rw [Nat.sub_zero,Nat.mul_div_cancel_left _ hn]

lemma cleanEnds.finer (c : cleanEnds S X Y W M E) (v : Finer n W D) (endCut : n ∈ D)
    (m : Matching S X Y n) : cleanEnds S X Y D M E := by
  have safe (x) (hx : x<n) (p : level W x ∉ M.image (level W)) :
      level D x ∉ M.image (level D) := by
    intro e
    obtain ⟨y,hy,z⟩ := mem_image.mp e
    have h : y<n := lt_of_not_ge (fun l =>
      (level_lt.mpr ⟨_,endCut,hx,l⟩).ne z.symm)
    exact p (mem_image.mpr ⟨_,hy,v _ h _ hx z⟩)
  intro a ha
  obtain ⟨l,r,u,t⟩ := c a ha
  exact ⟨l,r,safe _ (m.fit _ ha).1 u,safe _ (m.fit _ ha).2 t⟩

def ReadyAt (s : Stock) (Z : Row) (f : ℕ → ℕ) (p d r n : ℕ) (A B T : Row) :=
  StartData Z f (s.marks.image (location Z f)) (excluded Z f s.used) p d r (2*n) A B T

lemma ReadyAt.original (v : ReadyAt s Z f p d r n A B T) (m : Arrows n Z f)
    (cap : ∀ i, #(heads Z f {i}) ≤ r) :
    Prepared n r Z f s.marks s.used A (ticks (2*n) p) (ticks (2*n) (Plan.endSize p d)) :=
  ⟨m,cap,v.sub,v.ready.safe,v.ready.clear⟩

lemma ReadyAt.refined (v : ReadyAt s Z f p d r n A B T) (m : Arrows n Z f)
    (cap : ∀ i, #(heads Z f {i}) ≤ r) (hp : 0<p) :
    Prepared n r Z f s.marks s.used B (ticks (2*n) (Plan.endSize p d)) (ticks (2*n) (scaleEnd p d)) := by
  have u := v.ready.safe.sub v.starts.sub
  have h : 0 < Plan.endSize p d := hp.trans_le (Plan.first _ _ _).1
  have sub := Subset.trans v.starts.sub v.sub
  exact ⟨m,cap,sub,u.finer (Plan.refine_ticks hp h (Plan.first _ _ _).2 _)
    (ticks_last h _) (m.sorted.sub sub),v.starts.clear⟩

lemma ReadyAt.chord (v : ReadyAt s Z f p d r (n+1) A B T) (m : Arrows (n+1) Z f)
    (cap : ∀ i, #(heads Z f {i}) ≤ r) (hp : 0<p) (u : Sound n Z f M s)
    (a : Wired (basePath n (arrowsE Z f)) Z f) (width : unitWidth (2*(n+1)) p+r ≤ w)
    (hi : i ∈ T) (hj : j ∈ T) (ij : i<j) :
    Two (Moves n Z f s w) (j-i) := by
  have a₁ := v.starts.use hi
  have a₂ := v.starts.use hj
  rcases v.starts.partners _ hi _ hj with ⟨l,eq,z⟩|l
  · obtain ⟨_,_,_,_,p',b⟩ := (v.original m cap).use_feature u a (narrow hp _) l
    exact b.same (v.starts.sub a₁) (v.starts.sub a₂) ij.le eq z p' width
  have g := (Plan.first p d (8*d)).1
  obtain ⟨_,_,p',b⟩ := (v.refined m cap hp).add u a (narrow (hp.trans_le g) _) l
  exact b.cross a₁ a₂ ij.le p' ((Nat.add_le_add_right (unit_decreases hp g _) r).trans width)

def tax (K d : ℕ) := (K+1)^2*d
def starter (K d : ℕ) := tax K d*(2*Links.cost)

lemma ReadyAt.many {K : ℕ} (v : ReadyAt s Z f p d r n A B T)
    (hp : 0<p) (up : scaleEnd p d ≤ K) (hi : i ∈ T) :
    2*n ≤ tax K d * #(family Z f A (ticks (2*n) (Plan.endSize p d)) i) := by
  have l := (scale_size hp d).2.trans up
  exact (StartData.large_square v i hi).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ l) 2)))

theorem ReadyAt.first {K : ℕ} (v : ReadyAt s Z f p d r (n+1) A B T) (m : Arrows (n+1) Z f)
    (cap : ∀ i, #(heads Z f {i}) ≤ r) (hp : 0<p) (up : scaleEnd p d ≤ K)
    (u : Sound n Z f M s) (a : Wired (basePath n (arrowsE Z f)) Z f) :
    ∃ t H, Added n Z f (unitWidth (2*(n+1)) p+r) s t H ∧ 2*(n+1) ≤ starter K d * #H := by
  obtain ⟨i,hi⟩ := v.starts.nonempty
  obtain ⟨t,H,_,_,p',b⟩ := (v.original m cap).use_feature u a (narrow hp _) (v.starts.has _ hi)
  refine ⟨t,H,p',?_⟩
  rw [starter,Nat.mul_assoc]
  exact (v.many hp up hi).trans (Nat.mul_le_mul_left _ (b.count (v.starts.sub (v.starts.use hi))))

theorem ReadyAt.steps {K : ℕ} (v : ReadyAt s Z f p d r (n+1) A B T) (m : Arrows (n+1) Z f)
    (cap : ∀ i, #(heads Z f {i}) ≤ r) (hp : 0<p) (up : scaleEnd p d ≤ K)
    (u : Sound n Z f M s) (a : Wired (basePath n (arrowsE Z f)) Z f)
    (width : unitWidth (2*(n+1)) p+r ≤ w) (big : tax K d * (10*(r+1)) ≤ 2*(n+1)) :
    let l := unitWidth (2*(n+1)) (scaleEnd p d)
    Two (Moves n Z f s w) 1 ∧
    ∃ E, (∀ x ∈ E, Two (Moves n Z f s w) x) ∧ (∀ x ∈ E, x ≤ l) ∧ 2*l+1<48*d*#E := by
  refine ⟨?_,v.starts.generators (fun _ hi _ hj ij _ => v.chord m cap hp u a width hi hj ij)⟩
  obtain ⟨i,hi⟩ := v.starts.nonempty
  obtain ⟨_,_,_,_,p',b⟩ := (v.original m cap).use_feature u a (narrow hp _) (v.starts.has _ hi)
  have size := v.many hp up hi
  have pos := Nat.pos_of_mul_pos_right ((show 0<2*(n+1) by omega).trans_le size)
  exact b.unit (v.starts.sub (v.starts.use hi)) v.sub cap
    (Nat.le_of_mul_le_mul_left (big.trans size) pos) p' width
end CycleLengths.Shorten
