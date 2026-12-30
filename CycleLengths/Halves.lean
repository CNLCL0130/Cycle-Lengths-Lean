import CycleLengths.Charts
namespace CycleLengths.Raise
open Mesh Finset
variable {Q M L w z : ℕ} {J H X : Row} {β : ℚ} {f g : ℕ → ℕ} {φ ψ : ZMod M → ZMod M}

def leaves (M : ℕ) [NeZero M] (β : ℚ) (X H : Row) := keep (active M β X H) X

lemma leaves_sub [NeZero M] : leaves M β X H ⊆ X := filter_subset _ _

lemma Chart.onto [NeZero M] (c : Chart Q H f φ) (cl : Clean M L β X H) (mp : 0<M)
    (be : 0<β) (sub : J ⊆ range Q) (int : Interval J) (big : #H ≤ L*#J)
    {r : ZMod M} (hr : r ∈ active M β X H) :
    ∃ x ∈ J ∩ pull Q f (leaves M β X H), φ x = r :=
  c.lift sub (cl.hit mp be (c.inside sub) (c.int _ sub int) (by rwa [c.card sub]) hr)

lemma Chart.full [NeZero M] (c : Chart Q H f φ) (cl : Clean M L β X H) (mp : 0<M)
    (be : 0<β) (big : #H ≤ L*Q) :
    active M β X H ⊆ (residues M (pull Q f (leaves M β X H))).image φ := by
  intro r hr
  obtain ⟨x,hx,e⟩ := c.onto cl mp be (Subset.refl _)
    ⟨0,Q,by ext; simp⟩ (by rwa [card_range]) hr
  exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_inter.mp hx).2,e⟩

lemma Chart.supply [NeZero M] (c : Chart Q H f φ) (cl : Clean M L β X H) (mp : 0<M)
    (be : 0<β) (int : Interval H) (large : (M:ℚ) ≤ β*#H)
    (big : #H ≤ L*w) (fit : 3*w ≤ Q) :
    Supply M w β (Mesh.mean (leaves M β X H) H) (pull Q f (leaves M β X H)) := by
  constructor
  · have s := c.full cl mp be (big.trans (Nat.mul_le_mul_left _ (by omega)))
    exact (enough mp int large (active M β X H) X).trans
      (Nat.cast_le.mpr ((card_le_card s).trans card_image_le))
  intro J sub ij size
  have jq := sub.trans (range_mono fit)
  have bd := big.trans (Nat.mul_le_mul_left _ size)
  constructor
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨y,hy,eq⟩ := c.onto cl mp be jq ij bd (c.support hx)
    exact mem_image.mpr ⟨y,hy,c.faithful eq⟩
  have v := c.density (cl.regular mp be.le (active M β X H)) jq ij bd
  exact (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg _)).trans (card_mean _ _).le

lemma mirror [NeZero M] (c : Chart Q H f φ) (c' : Chart Q H g ψ)
    (cl : Clean M L β X H) (mp : 0<M) (be : 0<β) (big : #H ≤ L*Q)
    (eq : ∀ x y, φ x=ψ y → x+y+2=0) :
    Across M (pull Q f (leaves M β X H)) (pull Q g (leaves M β X H)) := by
  intro x hx
  obtain ⟨y,hy,e⟩ := c'.onto cl mp be (Subset.refl _) ⟨0,Q,by ext;simp⟩
    (by rwa [card_range]) (c.support hx)
  refine ⟨y,(mem_inter.mp hy).2,?_⟩
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat]
  exact eq _ _ e.symm

def plusHalf (Q z : ℕ) (X : Row) := pull Q (fun i => z+i) X
def minusHalf (Q z : ℕ) (X : Row) := pull Q (fun i => z-2-i) X

structure Halves (H : Row) (Q z : ℕ) : Prop where
  le : Q+1 ≤ z
  sep : 2 ≤ z
  right : Ico z (z+Q) ⊆ H
  left : Ico (z-1-Q) (z-1) ⊆ H

structure PairSupply (M w : ℕ) (β b : ℚ) (T U : Row) : Prop where
  plus : Supply M w β b T
  minus : Supply M w β b U
  forward : Across M T U
  backward : Across M U T

lemma halves [NeZero M] (p : Halves H Q z) (cl : Clean M L β X H) (mp : 0<M)
    (be : 0<β) (int : Interval H) (large : (M:ℚ) ≤ β*#H)
    (big : #H ≤ L*w) (fit : 3*w ≤ Q) :
    PairSupply M w β (mean (leaves M β X H) H)
      (plusHalf Q z (leaves M β X H)) (minusHalf Q z (leaves M β X H)) := by
  have l := p.le
  have h := p.sep
  have c := right_chart M p.right
  have c' := left_chart (Q:=Q) (z:=z-2) (H:=H) M (by omega)
    (by rw [show z-2+1=z-1 by omega];exact p.left)
  have e (x y : ZMod M) (v : (z:ZMod M)+x=((z-2:ℕ):ZMod M)-y) : x+y+2=0 := by
    rw [Nat.cast_sub h,Nat.cast_ofNat] at v
    have u := (eq_sub_iff_add_eq.mp (eq_sub_iff_add_eq.mp v))
    apply add_left_cancel (a:=(z:ZMod M))
    rwa [add_zero,← add_assoc,← add_assoc]
  have bd := big.trans (Nat.mul_le_mul_left L (by omega : w ≤ Q))
  exact ⟨c.supply cl mp be int large big fit,c'.supply cl mp be int large big fit,
    mirror c c' cl mp be bd e,mirror c' c cl mp be bd (fun x y h => by rw [add_comm x];exact e y x h.symm)⟩
end CycleLengths.Raise
