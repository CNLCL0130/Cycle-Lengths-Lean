import CycleLengths.Board
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M : Row} {f σ : ℕ → ℕ} {n r i j x y z a b c d : ℕ}
    {ε η u v : ℚ}

def arrivals (H : Row) (σ : ℕ → ℕ) (I J : Row) := (I ∩ H).filter fun i => σ i ∈ J

lemma mem_linksTo : i ∈ linksTo H σ I J ↔ i ∈ I ∧ i ∈ activeEnds H σ ∧ σ i ∈ J := by
  simp only [linksTo,mem_filter,mem_inter,and_assoc]

lemma Board.swap_link (s : Board n H σ) (a : i ∈ linksTo H σ I J) :
    σ i ∈ linksTo H σ J I := by
  obtain ⟨x,h,y⟩ := mem_linksTo.mp a
  exact mem_linksTo.mpr ⟨y,s.flip h,by rwa [s.inv]⟩

lemma Board.links_split (s : Board n H σ) (I J) : #(linksTo H σ I J) =
    #(arrivals H σ I J)+#(arrivals H σ J I) := by
  have eq : linksTo H σ I J = arrivals H σ I J ∪ (arrivals H σ J I).image σ := by
    ext i
    rw [mem_linksTo,mem_union,mem_image]
    simp only [arrivals,mem_filter,mem_inter]
    constructor
    · rintro ⟨u,h,v⟩
      rcases s.live.mp h with l|l
      · exact .inl ⟨⟨u,l⟩,v⟩
      exact .inr ⟨σ i,⟨⟨v,l⟩,by rwa [s.inv]⟩,s.inv i⟩
    rintro (⟨⟨u,h⟩,v⟩|⟨k,⟨⟨u,h⟩,v⟩,rfl⟩)
    · exact ⟨u,s.live.mpr (.inl h),v⟩
    exact ⟨v,s.flip (s.live.mpr (.inl h)),by rwa [s.inv]⟩
  rw [eq,card_union_of_disjoint,card_image_of_injective _ s.inv.injective]
  apply disjoint_left.mpr
  intro i hi h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact s.tail _ (mem_inter.mp (mem_filter.mp hx).1).2 (mem_inter.mp (mem_filter.mp hi).1).2

lemma balance_union (l : Disjoint X Y) (H) :
    balance H (X ∪ Y)=balance H X+balance H Y := by
  rw [balance_eq,balance_eq,balance_eq,union_sdiff_distrib,card_union_of_disjoint l,
    card_union_of_disjoint (l.mono sdiff_subset sdiff_subset)]
  push_cast;ring

lemma Board.debt_union (s : Board n H σ) (l : Disjoint X Y) (ε) :
    debt H σ ε (X ∪ Y)=debt H σ ε X+debt H σ ε Y-#(linksTo H σ X Y) := by
  have part (I J : Row) (d : Disjoint I J) :
      #(inbound H σ I) = #((inbound H σ (I ∪ J)) ∩ I)+#(arrivals H σ I J) := by
    have eq : inbound H σ I=inbound H σ (I ∪ J) ∩ I ∪ arrivals H σ I J := by
      ext i
      have k : σ i ∈ I → σ i ∉ J := fun h => disjoint_left.mp d h
      simp only [inbound,arrivals,mem_filter,mem_union,mem_inter]
      tauto
    rw [eq,card_union_of_disjoint]
    exact disjoint_left.mpr fun _ h g => (mem_filter.mp (mem_inter.mp h).1).2
      (mem_union_right _ (mem_filter.mp g).2)
  have a := part X Y l
  have b := part Y X l.symm
  rw [union_comm Y X] at b
  have r : #(inbound H σ (X ∪ Y)) =
      #(inbound H σ (X ∪ Y) ∩ X)+#(inbound H σ (X ∪ Y) ∩ Y) := by
    rw [← card_union_of_disjoint (l.mono inter_subset_right inter_subset_right),← inter_union_distrib_left,
      inter_eq_left.mpr (show inbound H σ (X ∪ Y) ⊆ X ∪ Y from
        fun _ h => (mem_inter.mp (mem_filter.mp h).1).1)]
  unfold debt
  rw [s.links_split,a,b,r,union_sdiff_distrib,card_union_of_disjoint (l.mono sdiff_subset sdiff_subset)]
  push_cast;ring

lemma Board.subadd (s : Board n H σ) (l : Disjoint X Y) (ε) :
    debt H σ ε (X ∪ Y) ≤ debt H σ ε X+debt H σ ε Y := by
  rw [s.debt_union l]
  exact sub_le_self _ (Nat.cast_nonneg _)

lemma Board.charge (s : Board n H σ) (l : Disjoint X Y) (lo : -u ≤ debt H σ ε (X ∪ Y))
    (hi : pressure H ε Y ≤ -η*#Y+v) :
    (#(linksTo H σ X Y):ℚ)+η*#Y ≤ pressure H ε X+(u+v) := by
  rw [s.debt_union l] at lo
  linarith [debt_le H σ ε X,debt_le H σ ε Y]

lemma Board.inbound_bound (s : Board n H σ) (H₁ : Row)
    (h : ∀ i ∈ inbound H σ X, σ i ∈ Y ∨ i ∈ H₁) :
    #(inbound H σ X) ≤ #(Y \ H)+#H₁ := by
  have sub : inbound H σ X ⊆ (Y \ H).image σ ∪ H₁ := by
    intro i hi
    have m := (mem_inter.mp (mem_filter.mp hi).1).2
    exact mem_union.mpr ((h _ hi).imp_left fun k => mem_image.mpr
      ⟨_,mem_sdiff.mpr ⟨k,s.tail _ m⟩,s.inv _⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))

lemma Board.debt_extra (s : Board n H σ) (ep : 0 ≤ ε) (small : ε ≤ 1)
    (X Y : Row) :
    debt H σ ε X ≤ debt H σ ε Y + #(X \ Y) + 3*#(Y \ X) := by
  have sub : inbound H σ X ⊆ inbound H σ Y ∪ (X \ Y) ∪ (Y \ X).image σ := by
    intro i hi
    obtain ⟨a,g⟩ := mem_filter.mp hi
    obtain ⟨b,h⟩ := mem_inter.mp a
    by_cases m : σ i ∈ Y
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨m,g⟩,s.inv i⟩)
    by_cases l : i ∈ Y
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨l,h⟩,m⟩))
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨b,l⟩))
  have x : (#(inbound H σ X):ℚ) ≤ #(inbound H σ Y)+#(X \ Y)+#(Y \ X) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) card_image_le))
  have z : Y \ H ⊆ (X \ H) ∪ (Y \ X) := by
    intro i hi;simp only [mem_sdiff,mem_union] at *;tauto
  have y : (#(Y \ H):ℚ) ≤ #(X \ H)+#(Y \ X) := by
    exact_mod_cast (card_le_card z).trans (card_union_le _ _)
  unfold debt
  linarith [mul_le_mul_of_nonneg_left y (by linarith : 0 ≤ 1+ε),
    mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℚ) #(Y \ X))]
end CycleLengths.Shorten
