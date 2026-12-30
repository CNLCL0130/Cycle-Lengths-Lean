import CycleLengths.Patches
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}

lemma Barrier.frame (o : Barrier H σ M F ε r m u)
    (sx : Patch M m X) (sy : Patch M m Y) (sz : Patch M m Z)
    (phase : follows r X Y Z) (ia : a ∈ X) (id : d ∈ X) (ie : e ∈ Y)
    (ik : k ∈ Y) (ig : g ∈ Z) (ih : h ∈ Z)
    (link : Pattern4 (coupled H F σ) p q a x y d e k g h)
    (order : a+r<min x y ∧ min x y+r<max x y ∧ max x y+r<d)
    (ek : e+r<k) (gh : g+r<h) : -u ≤ debt H σ ε (spanFour a x y d e k g h) := by
  apply o.quad ⟨order,ek,gh,phase.chain ia id ie ik ig ih⟩ (sx.clean ia id)
    (sy.clean ie ik) (sz.clean ig ih) link
  have t : spanFour a x y d e k g h ⊆ X ∪ Y ∪ Z := by
    apply union_subset_union _ (sz.convex _ ig _ ih)
    apply union_subset_union _ (sy.convex _ ie _ ik)
    apply Subset.trans _ (sx.convex _ ia _ id)
    intro i hi
    simp only [mem_union,mem_Icc] at *
    omega
  have := card_union_le X Y
  have := sx.small
  have := sy.small
  have := sz.small
  exact (card_le_card t).trans ((card_union_le _ _).trans (by omega))

def fourSpans (σ : ℕ → ℕ) (a x y d : ℕ) :=
  Icc a (min x y) ∪ Icc (max x y) d ∪ band (σ a) (σ x) ∪ band (σ y) (σ d)

lemma Barrier.ab (o : Barrier H σ M F ε r m u)
    (sx : Patch M m X) (sy : Patch M m Y) (sz : Patch M m Z) (phase : follows r X Y Z)
    (ay : castsTo H F σ X Y a) (xy : castsTo H F σ X Y x)
    (yz : castsTo H F σ X Z y) (dz : castsTo H F σ X Z d)
    (order : a+r<min x y ∧ min x y+r<max x y ∧ max x y+r<d)
    (e : r<apart (σ a) (σ x)) (g : r<apart (σ y) (σ d))
    (notboth : σ x<σ a ∨ σ d<σ y) : -u ≤ debt H σ ε (fourSpans σ a x y d) := by
  unfold apart at e g
  have b := ay.2.2
  have c := xy.2.2
  have i := yz.2.2
  have j := dz.2.2
  unfold fourSpans
  rcases lt_or_ge (σ a) (σ x) with h|h
  · rw [band_oriented h.le,band_symm (σ y),band_oriented (show σ d ≤ σ y by omega)]
    exact o.frame sx sy sz phase ay.1 dz.1 ay.2.1 xy.2.1 dz.2.1 yz.2.1
      (p:=true) (q:=false) ⟨⟨b,j⟩,c,i⟩ order (by omega) (by omega)
  rw [band_symm (σ a),band_oriented h]
  rcases lt_or_ge (σ y) (σ d) with t|t
  · rw [band_oriented t.le]
    exact o.frame sx sy sz phase ay.1 dz.1 xy.2.1 ay.2.1 yz.2.1 dz.2.1
      (p:=false) (q:=true) ⟨⟨b,j⟩,c,i⟩ order (by omega) (by omega)
  rw [band_symm (σ y),band_oriented t]
  exact o.frame sx sy sz phase ay.1 dz.1 xy.2.1 ay.2.1 dz.2.1 yz.2.1
    (p:=false) (q:=false) ⟨⟨b,j⟩,c,i⟩ order (by omega) (by omega)

lemma Barrier.ba (o : Barrier H σ M F ε r m u)
    (sx : Patch M m X) (sy : Patch M m Y) (sz : Patch M m Z) (phase : follows r X Y Z)
    (az : castsTo H F σ X Z a) (xy : castsTo H F σ X Y x)
    (yz : castsTo H F σ X Z y) (dy : castsTo H F σ X Y d)
    (order : a+r<min x y ∧ min x y+r<max x y ∧ max x y+r<d)
    (e : σ x+r<σ d) (g : σ a+r<σ y) :
    -u ≤ debt H σ ε (Icc a (min x y) ∪ Icc (max x y) d ∪ band (σ x) (σ d) ∪ band (σ a) (σ y)) := by
  rw [band_oriented (show σ x ≤ σ d by omega),band_oriented (show σ a ≤ σ y by omega)]
  exact o.frame sx sy sz phase az.1 dy.1 xy.2.1 dy.2.1 az.2.1 yz.2.1
    (p:=true) (q:=true) ⟨⟨az.2.2,dy.2.2⟩,xy.2.2,yz.2.2⟩ order e g

lemma follows.last_dis (o : follows r X Y Z) (ne : X.Nonempty) : Disjoint Y Z := by
  obtain ⟨x,m⟩ := ne
  rcases o with ⟨_,a⟩|⟨a,_⟩|⟨a,b⟩
  · exact a.dis
  · exact a.dis
  apply disjoint_left.mpr
  intro i hi u
  have := a _ u _ m
  have := b _ m _ hi
  omega

lemma Barrier.no_aabb (s : Board n H σ) (o : Barrier H σ M F ε r m u)
    (sx : Patch M m X) (sy : Patch M m Y) (sz : Patch M m Z) (phase : follows r X Y Z)
    (uy : remote r X Y) (uz : remote r X Z)
    (ay : castsTo H F σ X Y a) (xy : castsTo H F σ X Y x)
    (yz : castsTo H F σ X Z y) (dz : castsTo H F σ X Z d)
    (ax : a+r<x) (sep : x+r<y) (yd : y+r<d)
    (e : σ x+r<σ a) (g : σ d+r<σ y) (small : 4*L*u < b)
    (h : negative H σ ε L b a x) (k : negative H σ ε L b y d) : False := by
  have l := o.ab sx sy sz phase ay xy yz dz (by omega)
    (by unfold apart;omega) (by unfold apart;omega) (.inl (by omega))
  let I := band a x ∪ band (σ a) (σ x)
  let J := band y d ∪ band (σ y) (σ d)
  have sep' : Disjoint (band a x) (band y d) := by
    apply disjoint_left.mpr
    intro i p q
    rw [band_mem] at p q;omega
  have ys := band_sub sy.convex ay.2.1 xy.2.1
  have zs := band_sub sz.convex yz.2.1 dz.2.1
  have dis : Disjoint I J :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨sep',uz.dis.mono
      (band_sub sx.convex ay.1 xy.1) zs⟩,disjoint_union_right.mpr
      ⟨uy.dis.symm.mono ys (band_sub sx.convex yz.1 dz.1),
        (phase.last_dis ⟨a,ay.1⟩).mono ys zs⟩⟩
  have eq : fourSpans σ a x y d=I ∪ J := by
    have w : x ≤ y := by omega
    unfold fourSpans I J
    rw [min_eq_left w,max_eq_right w,band_oriented (show a ≤ x by omega),
      band_oriented (show y ≤ d by omega)]
    simp only [union_comm,union_left_comm,union_assoc]
  rw [eq] at l
  have j := mul_le_mul_of_nonneg_left (l.trans (s.subadd dis ε)) (by positivity : (0:ℚ) ≤ 4*L)
  unfold I J at j
  unfold negative at h k
  linarith [Nat.cast_nonneg (α:=ℚ) b]
end CycleLengths.Shorten
