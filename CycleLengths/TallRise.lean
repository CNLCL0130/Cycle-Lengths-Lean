import CycleLengths.PaySpans
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}

def climbs (S : Row) (σ : ℕ → ℕ) (r a b x y : ℕ) :=
  x ∈ S ∧ y ∈ S ∧ a ≤ x ∧ y ≤ b ∧ x+r<y ∧ σ x+r<σ y

lemma off_cuts (h : i ∈ Icc x y) (m : i ∉ cutsNear w x y) (l : r ≤ w) :
    x+r < i ∧ i+r<y := by
  rw [mem_Icc] at h
  simp only [cutsNear,mem_union,disk_mem] at m
  omega

lemma climbs.tallest (h : climbs S σ r a b i j) (z : r ≤ w) :
    ∃ x y, climbs S σ r a b x y ∧ σ j-σ i ≤ σ y-σ x ∧
      ∀ k ∈ S, k ∈ Icc x y → k ∉ cutsNear w x y → σ k ∈ band (σ x) (σ y) := by
  classical
  let P := (S ×ˢ S).filter fun t => climbs S σ r a b t.1 t.2
  have hit {x y} (l : climbs S σ r a b x y) : (x,y) ∈ P :=
    mem_filter.mpr ⟨mem_product.mpr ⟨l.1,l.2.1⟩,l⟩
  obtain ⟨⟨x,y⟩,m,k⟩ := exists_max_image P (fun t => σ t.2-σ t.1) ⟨_,hit h⟩
  have p : climbs S σ r a b x y := (mem_filter.mp m).2
  refine ⟨x,y,p,k _ (hit h),?_⟩
  obtain ⟨hx,hy,l,u,_,d⟩ := p
  intro t ht e f
  obtain ⟨g,q⟩ := off_cuts e f z
  rw [band_mem]
  have v : σ x ≤ σ t := by
    by_contra! lt
    have test : climbs S σ r a b t y := ⟨ht,hy,by omega,u,q,by omega⟩
    have : σ y-σ t ≤ σ y-σ x := k _ (hit test)
    omega
  have o : σ t ≤ σ y := by
    by_contra! lt
    have test : climbs S σ r a b x t := ⟨hx,ht,l,by omega,g,by omega⟩
    have : σ t-σ x ≤ σ y-σ x := k _ (hit test)
    omega
  omega

structure Slack (r w L t : ℕ) (u v : ℚ) : Prop where
  pos : 0<L
  lead : r ≤ w
  count : r+1 ≤ t
  cost : u ≤ t
  error : v ≤ (L:ℚ)*t

def dilation (F : Row) (w L t a b : ℕ) := 2*L*(excess F w a b+t)

lemma Solo.rise_bound (s : Board n H σ) (q : Solo H σ F S ε r w L u v)
    (ep : 0 ≤ ε) (sl : Slack r w L t u v) (h : climbs S σ r a b i j) :
    σ j-σ i ≤ dilation F w L t a b := by
  obtain ⟨x,y,k,d,all⟩ := h.tallest sl.lead
  obtain ⟨l,m,bx,by',gx,gy⟩ := k
  have z := (q.paid (U:=∅) s ep sl.pos l m
    (fun _ h e f => mem_union_left _ (all _ h e f))).1
  have low := q.rise _ l _ m gx gy
  have bound : (#(band (σ x) (σ y)):ℚ) ≤ (dilation F w L t a b:ℚ) := by
    rw [card_empty,Nat.cast_zero,add_zero] at z
    have cmp : (excess F w x y:ℚ) ≤ excess F w a b := Nat.cast_le.mpr (excess_mono _ bx by')
    have pl : (0:ℚ) ≤ L := by positivity
    unfold dilation
    push_cast
    linarith [sl.error,mul_le_mul_of_nonneg_left ((neg_le_neg sl.cost).trans low) pl,
      mul_le_mul_of_nonneg_left cmp pl,mul_nonneg pl (Nat.cast_nonneg (α:=ℚ) (excess F w a b)),
      Nat.cast_nonneg (α:=ℚ) #(Icc x y \ H)]
  have z' : #(band (σ x) (σ y)) ≤ dilation F w L t a b := Nat.cast_le.mp bound
  rw [band_size,apart] at z'
  omega

lemma Solo.outside (s : Board n H σ) (q : Solo H σ F S ε r w L u v)
    (ep : 0 ≤ ε) (sl : Slack r w L t u v) (a : x ∈ S) (b : y ∈ S)
    (k : i ∈ S) (l : i ∈ Icc x y) (h : i ∉ cutsNear w x y) :
    σ i ∈ band (σ x) (σ y) ∪ cutsNear (dilation F w L t x y) (σ x) (σ y) := by
  obtain ⟨m,g⟩ := off_cuts l h sl.lead
  have f : r ≤ dilation F w L t x y := by
    have p := sl.pos
    have z := sl.count
    exact (show r ≤ excess F w x y+t by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have p : σ i ≤ σ x + dilation F w L t x y := by
    by_cases c : σ x+r<σ i
    · have z := q.rise_bound s ep sl (show climbs S σ r x y x i from
        ⟨a,k,le_rfl,by omega,m,c⟩)
      omega
    omega
  have o : σ y ≤ σ i + dilation F w L t x y := by
    by_cases c : σ i+r<σ y
    · have z := q.rise_bound s ep sl (show climbs S σ r x y i y from
        ⟨k,b,by omega,le_rfl,g,c⟩)
      omega
    omega
  simp only [mem_union,band_mem,cutsNear,disk_mem]
  omega
end CycleLengths.Shorten
