import CycleLengths.RegularData
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}
variable {i j : Tile} {k u z : ℕ} {W B S N : Row} {I : Finset Row} {J K : Tile → Row}
variable {α : Type*} {Γ : SimpleGraph α} {P₀ : Segment Γ n} {Y₀ : Row}

variable {d : ℕ}

lemma skips_base (n : ℕ) (z : Skips T f) : Wired (basePath n (arrowsE T f)) T f := by
  intro x h
  have := z x h
  exact ⟨show x ≠ f x by omega,.inr (mem_image_of_mem (arrow f) h)⟩

theorem assemble (a : RawPacking n T f M d r k) (ar : Arrows (n+1) T f)
    (cap : ∀ x, #(heads T f {x}) ≤ r) (skip : Skips T f) (hd : 0<d) :
    ∃ g D W Y E, RegularData n k r T f M D W Y E g ∧
      d*(g+1) ≤ k.sqrt ∧
      Shorten.width T f W ≤ g*(4*(unitWidth (4*(n+1)) k.sqrt+r)) ∧
      d*#(T \ Y) ≤ expense n d k r #M g := by
  obtain ⟨p,Z,B,C,L,R,U,V,O,raw,sub,_,sh,few,grp,loss⟩ := a
  let g := #(families Z C)
  have g1 : d*(g+1) ≤ k.sqrt := Nat.le_sqrt'.mpr grp
  have g2 : g+1 ≤ d*(g+1) := Nat.le_mul_of_pos_left _ hd
  have g3 := Nat.sqrt_le_self k
  obtain ⟨A,s,cut,x,y,c⟩ := raw.clamps ar (show 0<k.sqrt by omega)
  let G := A.image Prod.fst
  have small : #G ≤ g := by
    have q := image_subset_image (f:=Prod.fst) s
    rw [image_image] at q
    exact card_le_card q
  have count := (card_le_card s).trans few
  have v := raw.rig s c
  let W := held x y G
  let E := wiring x y G
  have cost : Shorten.width T f W ≤ g*(4*(unitWidth (4*(n+1)) k.sqrt+r)) :=
    (v.cost cap).trans (Nat.mul_le_mul_right _ small)
  have es : #E ≤ g*4 := (wiring_size _ _ _).trans (Nat.mul_le_mul_right _ small)
  obtain ⟨H,D,b,m⟩ := maximal_progress n G x y
  have re := v.turn_rows b m raw s c
  obtain ⟨S,I,win,lim,dmg,o⟩ := pack_windows ar cap raw s (hd.trans_le p) sub
    (fun _ h => short_bound d k _ _ hd (sh _ h)) (show W=held x y (A.image Prod.fst) from rfl)
    count (show #G ≤ k by omega)
  let Y := longKept Z C A ∪ S
  have le : unitWidth (2*(n+1)) k ≤ 2*capacity n k r := by unfold capacity;omega
  have support := (rows_on_path raw s win le re b.full b.route skip
    (b.route.enlarge v.wire) (skips_base n skip)).1
  refine ⟨g,D,W,spare Y f E,E,⟨Subset.trans (filter_subset _ _)
    (WindowsFor.account raw s win).2.2.2,fun _ h => support _ (mem_filter.mp h).1,
    b.full,v.mark,v.wire,es,b.route,?_,?_⟩,g1,cost,?_⟩
  · intro α Γ P r' wire
    have z := (rows_on_path raw s win le re b.full b.route skip r' wire).2
    have e : LeavesZero A I L R :=
      ⟨o,fun _ h => (c _ (mem_image_of_mem _ h)).nozero h rfl⟩
    exact ⟨_,_,_,_,card_image_le.trans lim,count,small,re.zero r' e,z⟩
  · have z := (rows_on_path raw s win le re b.full b.route skip
      (b.route.enlarge v.wire) (skips_base n skip)).2
    have e : LeavesZero A I L R :=
      ⟨o,fun _ h => (c _ (mem_image_of_mem _ h)).nozero h rfl⟩
    exact ⟨_,_,_,_,card_image_le.trans lim,count,small,re.zero b.route e,
      z.draw (supply_rows raw s win re b.full b.route skip c)⟩
  have r1 : #(Z \ longKept Z C A) ≤ g*(2*(k.sqrt+1))*capacity n k r :=
    (raw.lost s).trans (Nat.mul_le_mul_right _ cut)
  have r2 := dmg.trans (Nat.add_le_add_right cost _)
  have r3 := (spare_loss Y f E).trans (Nat.mul_le_mul_left _ es)
  have l := drop_union T Z B (longKept Z C A) S (spare Y f E)
  have bound := Nat.mul_le_mul_left d (l.trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) r1) r2) r3))
  unfold expense
  simp only [Nat.mul_add] at bound
  simp only [Nat.mul_add] at loss ⊢
  omega
end CycleLengths.Arrangement
