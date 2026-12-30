import CycleLengths.Occupied
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι : Type*} {S A B : Finset ι} {n d u p q r : ℕ} {X Y : ι → ℕ}
  {C D M E : Row}

def cleanEnds (S : Finset ι) (X Y : ι → ℕ) (D M E : Row) :=
  ∀ i ∈ S, X i ∉ E ∧ Y i ∉ E ∧ level D (X i) ∉ M.image (level D) ∧
    level D (Y i) ∉ M.image (level D)

lemma cleanEnds.sub (a : cleanEnds S X Y D M E) (s : A ⊆ S) :
    cleanEnds A X Y D M E := fun _ h => a _ (s h)

theorem clean_up [DecidableEq ι] (m : Matching S X Y n) (h : Narrow n D u) (M E C : Row) (r : ℕ) :
    ∃ A ⊆ S, #(S \ A) ≤ #E+#M*u+#C*(2*r+1) ∧ cleanEnds A X Y D M E ∧ margins A X Y C r := by
  classical
  let H := E ∪ strips C r
  let B := S \ touch S X Y H
  have s : B ⊆ S := sdiff_subset
  obtain ⟨A,a,b,v⟩ := (m.sub s).clear_cells h (M.image (level D))
  have t (i) (hi : i ∈ A) : X i ∉ H ∧ Y i ∉ H := by
    have k := mem_sdiff.mp (a hi)
    exact ⟨fun e => k.2 (mem_filter.mpr ⟨k.1,.inl e⟩),fun e => k.2 (mem_filter.mpr ⟨k.1,.inr e⟩)⟩
  refine ⟨A,Subset.trans a s,?_,?_,?_⟩
  · rw [sdiff_chain s a]
    have c : #(S \ B) ≤ #E+#C*(2*r+1) :=
      (remove_cost _ _).trans ((m.touch_count _).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (strips_count _ _) _)))
    have := b.trans (Nat.mul_le_mul_right _ card_image_le)
    omega
  · exact fun i hi => ⟨fun e => (t i hi).1 (mem_union_left _ e),
      fun e => (t i hi).2 (mem_union_left _ e),v i hi⟩
  exact fun i hi => ⟨fun e => (t i hi).1 (mem_union_right _ e),
      fun e => (t i hi).2 (mem_union_right _ e)⟩

def heavy (S : Finset ι) (X Y : ι → ℕ) (C : Row) (n d : ℕ) :=
  ∀ i ∈ S, denseAt S (targets X Y (level C)) ((#C+1)^2*d) n i

structure Screened (A : Finset ι) (X Y : ι → ℕ) (D C M E : Row) (r n d : ℕ) : Prop where
  long : ∀ i ∈ A, level D (X i)<level D (Y i)
  safe : cleanEnds A X Y D M E
  clear : margins A X Y C r
  rich : heavy A X Y C n d

theorem screen [DecidableEq ι] (m : Matching S X Y n) (h : Narrow n D u) (M E C : Row) (r d : ℕ)
    (long : ∀ i ∈ S, level D (X i)<level D (Y i)) :
    ∃ A ⊆ S, d*#(S \ A) ≤ d*(#E+#M*u+#C*(2*r+1))+n ∧ Screened A X Y D C M E r n d := by
  obtain ⟨B,t,c,v,g⟩ := clean_up m h M E C r
  obtain ⟨A,s,e,k⟩ := dense_filter B _ n d _ (target_count B X Y C) (by positivity)
  have z := Subset.trans s t
  refine ⟨A,z,?_,fun _ hi => long _ (z hi),v.sub s,g.sub s (Subset.refl _),k⟩
  rw [sdiff_chain t s,Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left d c) e

lemma take_short [DecidableEq ι] (s : A ⊆ S) (t : B ⊆ S) (dis : Disjoint A B)
    {T : Finset ι} (l : T ⊆ A) :
    #(S \ (T ∪ B))=#(S \ (A ∪ B))+#(A \ T) := by
  have a := card_sdiff_add_card_eq_card (union_subset (Subset.trans l s) t)
  have b := card_sdiff_add_card_eq_card (union_subset s t)
  rw [card_union_of_disjoint (dis.mono_left l)] at a
  rw [card_union_of_disjoint dis] at b
  have := card_sdiff_add_card_eq_card l
  omega

theorem outer_choice [DecidableEq ι] (m : Matching S X Y n) (le : ∀ i ∈ S, X i ≤ Y i)
    (hp : 0<p) (marks : 2*d*#M ≤ p) (h : p ≤ n)
    (margin : d*#C*(2*r+1) ≤ n)
    (band : d*#(linkBand n p q S (fun i => Y i-X i)) ≤ n) (E : Row) :
    ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧
      d*#(S \ (A ∪ B)) ≤ d*#E+4*n ∧
      Screened A X Y (ticks n p) C M E r n d ∧ (∀ i ∈ B, q*(Y i-X i)<n) := by
  obtain ⟨U,s,B,t,dis,c,l,b⟩ := long_short m hp le q
  obtain ⟨A,u,v,w⟩ := screen (m.sub s) (narrow hp n) M E C r d l
  refine ⟨A,Subset.trans u s,B,t,dis.mono_left u,?_,w,b⟩
  rw [take_short s t dis u,Nat.mul_add]
  have a := (Nat.mul_le_mul_left d c).trans band
  have y := (Nat.mul_le_mul_right (unitWidth n p) marks).trans (unit_small hp h)
  unfold unitWidth at y
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2,Nat.mul_assoc d] at y
  rw [Nat.mul_assoc] at margin
  rw [Nat.mul_add,Nat.mul_add] at v
  omega
end CycleLengths.Shorten
