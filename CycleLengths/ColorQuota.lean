import CycleLengths.Paint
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


structure Quota (X : Row) (L C r w b d : ℕ) (u v : ℚ) : Prop where
  pos : 0<C
  short : r ≤ w
  gap : r ≤ b
  limit : (L:ℚ)*(u+2*w+2)+2*v ≤ b
  ample : C*(avoidSize C w b+12*w+5+d) ≤ #X
  overhead : (C:ℚ)*(2*branchError L w d u v) ≤ #X

lemma Quota.charge (k : Quota X L C r w b d u v) (a : activeColor C X A) :
    2*branchError L w d u v ≤ #(X ∩ A) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr k.pos : (0:ℚ) < C)
  exact k.overhead.trans (Nat.cast_le.mpr (le_trans (show #X ≤ 4*#X by omega) a) |>.trans
    (Nat.cast_mul C #(X ∩ A)).le)

lemma Quota.many (k : Quota X L C r w b d u v) (a : activeColor C X A) (l : #(X \ G) ≤ d) :
    avoidSize C w b < #((X ∩ A) ∩ G) ∧ 12*w+4 < #((X ∩ A) ∩ G) := by
  have h := Nat.le_of_mul_le_mul_left (k.ample.trans ((show #X ≤ 4*#X by omega).trans a)) k.pos
  have q := (card_le_card (sdiff_subset_sdiff (inter_subset_left (s₁:=X) (s₂:=A)) (Subset.refl G))).trans l
  have t := card_sdiff_add_card_inter (X ∩ A) G
  omega

def seen (R : Row) (σ tag dest₀ : ℕ → ℕ) (a c : ℕ) :=
  ∃ x ∈ R, tag x=a ∧ dest₀ (σ x)=c

structure Survey (H S R X G : Row) (σ tag dest₀ : ℕ → ℕ)
    (a N L C r w b d : ℕ) (u v : ℚ) : Prop where
  sub : R ⊆ S
  index : Indexed X S tag a
  solid : Solid X
  quota : Quota X L C r w b d u v
  lost : #(X \ G) ≤ d
  stats : Sample H X G (paint S σ dest₀) σ C N r w
  active : ∀ c, seen R σ tag dest₀ a c → c<N ∧ activeColor C X (paint S σ dest₀ c)

lemma Survey.occurs (q : Survey H S R X G σ tag dest₀ a N L C r w b d u v)
    (l : seen R σ tag dest₀ a c) : (X ∩ paint S σ dest₀ c).Nonempty := by
  obtain ⟨i,h,g,t⟩ := l
  exact ⟨_,mem_inter.mpr ⟨(q.index _ (q.sub h)).mpr g,mem_filter.mpr ⟨q.sub h,t⟩⟩⟩

lemma Survey.supply (q : Survey H S R X G σ tag dest₀ a N L C r w b d u v)
    (l : seen R σ tag dest₀ a c) : Available (X ∩ paint S σ dest₀ c) σ r w C G :=
  q.stats.supply _ (q.active _ l).1 (q.active _ l).2

lemma Survey.single (q : Survey H S R X G σ tag dest₀ a N L C r w b d u v)
    (z : Zoning H σ M F r m S tag dest₀ pieces big) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (ep : 0 ≤ ε)
    (l : seen R σ tag dest₀ a c) (t : seen R σ tag dest₀ a e)
    (p : DenseSide H ε L v (part S dest₀ c)) (h : DenseSide H ε L v (part S dest₀ e)) : c=e := by
  by_contra ne
  obtain ⟨i,g⟩ := q.occurs l
  obtain ⟨j,k⟩ := q.occurs t
  have f : Duplex H σ M F ε r m L v (pieces a) (big c) (big e)
      (X ∩ paint S σ dest₀ c) (X ∩ paint S σ dest₀ e) :=
    ⟨z.fine _,z.coarse _,z.coarse _,z.color_far q.index g,z.color_far q.index k,z.far _ _ ne,
      fun _ i => z.to_color q.index i,fun _ j => z.to_color q.index j,z.targets p X,z.targets h X⟩
  exact f.false_of_good s o ep q.quota.gap q.quota.limit
    (q.quota.many (q.active _ l).2 q.lost).1 (q.quota.many (q.active _ t).2 q.lost).1
    (q.supply l) (q.supply t)
end CycleLengths.Shorten
