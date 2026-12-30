import CycleLengths.MixedCredit
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {P R : Row} {big : ℕ → Row} {dest₀ : ℕ → ℕ} {dense : ℕ → Prop}

variable {K E : ℚ}
open scoped Classical


lemma Board.debt_mass (ep : 0 ≤ ε) (H σ X) : debt H σ ε X ≤ #X := by
  apply (debt_le _ _ _ _).trans
  rw [pressure_eq]
  exact sub_le_self _ (mul_nonneg (by linarith) (Nat.cast_nonneg _))

def tooFar (L w : ℕ) (u v : ℚ) (J : Row) := (L:ℚ)*(u+2*w+2)+2*v < #J

lemma Board.clash (s : Board n H σ) (ep : 0 ≤ ε)
    (xy : Disjoint I Y) (xz : Disjoint I Z) (yz : Disjoint Y Z)
    (cost : #I ≤ 2*w+2) (lo : -u ≤ debt H σ ε (I ∪ Y ∪ Z))
    (y : (L:ℚ)*pressure H ε Y ≤ -(#Y:ℚ)+v)
    (z : (L:ℚ)*pressure H ε Z ≤ -(#Z:ℚ)+v)
    (far : tooFar L w u v Y) : False := by
  have b := (lo.trans (s.subadd (disjoint_union_left.mpr ⟨xz,yz⟩) ε)).trans
    (add_le_add ((s.subadd xy ε).trans (add_le_add (Board.debt_mass ep _ _ _) (debt_le _ _ _ _)))
      (debt_le _ _ _ _))
  have t : (#I:ℚ) ≤ 2*(w:ℚ)+2 := by exact_mod_cast cost
  have p : (0:ℚ) ≤ L := Nat.cast_nonneg _
  unfold tooFar at far
  linarith [mul_le_mul_of_nonneg_left b p,mul_le_mul_of_nonneg_left t p,Nat.cast_nonneg (α:=ℚ) #Z]

structure Duplex (H : Row) (σ : ℕ → ℕ) (M F : Row) (ε : ℚ) (r m L : ℕ)
    (v : ℚ) (X Y Z A B : Row) : Prop where
  sx : Patch M m X
  sy : Patch M m Y
  sz : Patch M m Z
  xy : remote r X Y
  xz : remote r X Z
  yz : remote r Y Z
  first : ∀ i ∈ A, castsTo H F σ X Y i
  last : ∀ i ∈ B, castsTo H F σ X Z i
  denA : DenseSide H ε L v (A.image σ)
  denB : DenseSide H ε L v (B.image σ)

lemma Duplex.swap (d : Duplex H σ M F ε r m L v X Y Z A B) :
    Duplex H σ M F ε r m L v X Z Y B A :=
  ⟨d.sx,d.sz,d.sy,d.xz,d.xy,d.yz.symm,d.last,d.first,d.denB,d.denA⟩

lemma Duplex.impossible (s : Board n H σ) (f : Duplex H σ M F ε r m L v X Y Z A B)
    (ep : 0 ≤ ε) (xa : x ∈ A) (ya : y ∈ A) (ab : a ∈ B) (bb : b ∈ B)
    (ix : I ⊆ X) (cost : #I ≤ 2*w+2)
    (lo : -u ≤ debt H σ ε (I ∪ band (σ x) (σ y) ∪ band (σ a) (σ b)))
    (far : tooFar L w u v (band (σ x) (σ y))) : False := by
  have j := band_sub f.sy.convex (f.first _ xa).2.1 (f.first _ ya).2.1
  have k := band_sub f.sz.convex (f.last _ ab).2.1 (f.last _ bb).2.1
  exact s.clash ep (f.xy.dis.mono ix j) (f.xz.dis.mono ix k) (f.yz.dis.mono j k) cost lo
    (f.denA _ (mem_image_of_mem _ xa) _ (mem_image_of_mem _ ya))
    (f.denB _ (mem_image_of_mem _ ab) _ (mem_image_of_mem _ bb)) far

lemma tight (l : apart a i ≤ w) : a ≤ i+w ∧ i ≤ a+w := by unfold apart at l;omega

theorem Duplex.conflict (s : Board n H σ) (o : Barrier H σ M F ε r m u)
    (f : Duplex H σ M F ε r m L v X Y Z A B) (ep : 0 ≤ ε) (phase : follows r X Y Z)
    (xa : x ∈ A) (ya : y ∈ A) (gap : x+3*w<y) (sep : r<apart (σ x) (σ y))
    (far : tooFar L w u v (band (σ x) (σ y)))
    (p : Bracket B σ r w x i a b) (q : Bracket B σ r w y j c d) (g : 3*w<apart i j) : False := by
  have l := p.before
  have h := p.after
  have m := p.hi
  have n := p.lo
  have t := q.before
  have k := q.after
  have g₁ := q.hi
  have g₂ := q.lo
  have al := tight p.lower
  have bu := tight p.upper
  have cl := tight q.lower
  have du := tight q.upper
  have ma := f.first _ xa
  have mb := f.first _ ya
  have g' : i+3*w<j ∨ j+3*w < i := by unfold apart at g; omega
  have sep' : σ x+r<σ y ∨ σ y+r<σ x := by unfold apart at sep;omega
  by_cases e : σ y<σ x ∨ j < i
  · have z := o.ab f.sx f.sy f.sz phase ma mb (f.last _ p.right) (f.last _ q.right)
      (by omega) sep (by unfold apart;omega) (by omega)
    unfold fourSpans at z
    rw [min_eq_right (by omega : b ≤ y),max_eq_left (by omega : b ≤ y)] at z
    exact f.impossible (w:=w) s ep xa ya p.right q.right
      (union_subset (f.sx.convex _ ma.1 _ (f.last _ p.right).1)
        (f.sx.convex _ mb.1 _ (f.last _ q.right).1))
      ((card_union_le _ _).trans (by rw [Nat.card_Icc,Nat.card_Icc];omega)) z far
  have z := o.ba f.sx f.sy f.sz phase (f.last _ p.left) ma (f.last _ q.left) mb
    (by omega) (by omega) (by omega)
  rw [min_eq_left (by omega : x ≤ c),max_eq_right (by omega : x ≤ c)] at z
  exact f.impossible (w:=w) s ep xa ya p.left q.left
    (union_subset (f.sx.convex _ (f.last _ p.left).1 _ ma.1)
      (f.sx.convex _ (f.last _ q.left).1 _ mb.1))
    ((card_union_le _ _).trans (by rw [Nat.card_Icc,Nat.card_Icc];omega)) z far
end CycleLengths.Shorten
