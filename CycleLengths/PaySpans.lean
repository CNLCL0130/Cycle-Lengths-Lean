import CycleLengths.NoCheap
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}

variable {L : ℕ} {S : Row}

def band (x y : ℕ) := Icc (min x y) (max x y)
lemma band_mem : i ∈ band x y ↔ min x y ≤ i ∧ i ≤ max x y := mem_Icc
lemma band_left (x y : ℕ) : x ∈ band x y := band_mem.mpr (by omega)
lemma band_right (x y : ℕ) : y ∈ band x y := band_mem.mpr (by omega)
lemma band_symm (x y : ℕ) : band x y=band y x := by simp [band,min_comm,max_comm]
lemma band_size (x y : ℕ) : #(band x y)=apart x y+1 := by rw [band,Nat.card_Icc,apart];omega
lemma band_oriented (h : x ≤ y) : band x y=Icc x y := by rw [band,min_eq_left h,max_eq_right h]
lemma band_sub (h : Solid X) (p : x ∈ X) (q : y ∈ X) : band x y ⊆ X :=
  fun _ m => h.band p q (band_mem.mp m).1 (band_mem.mp m).2

def cutsNear (w a b : ℕ) := disk w a ∪ disk w b
lemma cuts_size (w a b) : #(cutsNear w a b) ≤ 4*w+2 :=
  (card_union_le _ _).trans ((Nat.add_le_add (disk_size _ _) (disk_size _ _)).trans (by omega))

lemma near_if_short {w : ℕ} (i : z ∈ Icc a b) (h : y ∉ Icc a b)
    (l : apart z y ≤ w) : z ∈ cutsNear w a b := by
  simp only [cutsNear,mem_union,disk_mem]
  rw [mem_Icc] at i h
  unfold apart at l
  omega

def excess (F : Row) (w a b : ℕ) := #(Icc a b ∩ F)+(4*w+2)

lemma excess_mono {w} (F : Row) (l : a ≤ x) (u : y ≤ b) :
    excess F w x y ≤ excess F w a b := by
  apply Nat.add_le_add_right
  apply card_le_card
  exact inter_subset_inter (Icc_subset_Icc l u) (Subset.refl _)

structure Solo (H : Row) (σ : ℕ → ℕ) (F S : Row) (ε : ℚ) (r w L : ℕ) (u v : ℚ) : Prop where
  split : ∀ x ∈ S, ∀ y ∈ S, Disjoint (Icc x y) (band (σ x) (σ y))
  inflow : ∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ inbound H σ (Icc x y),
    i ∈ S ∨ i ∈ F ∨ i ∈ cutsNear w x y
  low : ∀ x ∈ S, ∀ y ∈ S,
    L*pressure H ε (band (σ x) (σ y)) ≤ -(#(band (σ x) (σ y)):ℚ)+v
  rise : ∀ x ∈ S, ∀ y ∈ S, x+r<y → σ x+r<σ y →
    -u ≤ debt H σ ε (Icc x y ∪ band (σ x) (σ y))

lemma in_inbound (h : i ∈ inbound H σ I) : i ∈ I := (mem_inter.mp (mem_filter.mp h).1).1

lemma Board.local_in (s : Board n H σ) (d : Disjoint I J) (ep : 0 ≤ ε)
    (lost : inbound H σ I ⊆ linksTo H σ I J ∪ B) :
    debt H σ ε (I ∪ J) ≤ pressure H ε J+#B-#(I \ H) := by
  have m : (#(inbound H σ I):ℚ) ≤ #(linksTo H σ I J)+#B := by
    exact_mod_cast (card_le_card lost).trans (card_union_le _ _)
  rw [s.debt_union d,debt]
  linarith [debt_le H σ ε J,mul_nonneg ep (Nat.cast_nonneg (α:=ℚ) #(I \ H))]

lemma Solo.paid {w : ℕ} (s : Board n H σ) (q : Solo H σ F S ε r w L u v)
    (ep : 0 ≤ ε) (p : 1 ≤ L)
    (a : x ∈ S) (b : y ∈ S) (cover : ∀ i ∈ S, i ∈ Icc x y → i ∉ cutsNear w x y → σ i ∈ band (σ x) (σ y) ∪ U) :
    let I := Icc x y
    let J := band (σ x) (σ y)
    (L:ℚ)*debt H σ ε (I ∪ J) ≤ - (#J:ℚ)+v+L*((excess F w x y:ℚ)+#U)-#(I \ H) ∧
    #I ≤ 2*#(I \ H)+#J+excess F w x y+#U := by
  let I := Icc x y
  let J := band (σ x) (σ y)
  let B := (I ∩ F) ∪ cutsNear w x y ∪ U.image σ
  have bound : #B ≤ excess F w x y+#U :=
    (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add_left (cuts_size w x y) _)) card_image_le)
  have sub : inbound H σ I ⊆ linksTo H σ I J ∪ B := by
    intro i hi
    have m := in_inbound hi
    rcases q.inflow _ a _ b _ hi with h|h|h
    · by_cases c : i ∈ cutsNear w x y
      · exact mem_union_right _ (mem_union_left _ (mem_union_right _ c))
      rcases mem_union.mp (cover _ h m c) with z|z
      · exact mem_union_left _ (mem_linksTo.mpr
          ⟨m,s.live.mpr (.inl (mem_inter.mp (mem_filter.mp hi).1).2),z⟩)
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,z,s.inv i⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨m,h⟩)))
    exact mem_union_right _ (mem_union_left _ (mem_union_right _ h))
  constructor
  · have z := s.local_in (q.split _ a _ b) ep sub
    have l : (1:ℚ) ≤ L := by exact_mod_cast p
    have t : (#B:ℚ) ≤ (excess F w x y:ℚ)+#U := by exact_mod_cast bound
    have e : (L:ℚ)*debt H σ ε (I ∪ J) ≤ L*(pressure H ε J+#B-#(I \ H)) :=
      mul_le_mul_of_nonneg_left z (by positivity)
    change (L:ℚ)*debt H σ ε (I ∪ J) ≤ -(#J:ℚ)+v+L*((excess F w x y:ℚ)+#U)-#(I \ H)
    have h : L*pressure H ε J ≤ -(#J:ℚ)+v := q.low _ a _ b
    linarith [mul_le_mul_of_nonneg_left t (by positivity : (0:ℚ) ≤ L),
      mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℚ) #(I \ H))]
  have heads : I ∩ H ⊆ (I \ H).image σ ∪ J.image σ ∪ B := by
    intro i hi
    have h := (mem_inter.mp hi).2
    by_cases c : σ i ∈ I
    · exact mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨c,s.tail _ h⟩,s.inv i⟩))
    rcases mem_union.mp (sub (mem_filter.mpr ⟨hi,c⟩)) with k|k
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,(mem_linksTo.mp k).2.2,s.inv i⟩))
    exact mem_union_right _ k
  have h := (card_le_card heads).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) bound))
  have := card_sdiff_add_card_inter I H
  change #I ≤ 2*#(I \ H)+#J+excess F w x y+#U
  omega
end CycleLengths.Shorten
