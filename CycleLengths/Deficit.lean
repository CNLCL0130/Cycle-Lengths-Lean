import CycleLengths.CutSymbols
namespace CycleLengths.Shorten
open Finset Mesh
variable {T X Y U W : Row} {f : ℕ → ℕ} {p q m : ℕ} {ε c r L : ℚ}

def pi (T : Row) (f : ℕ → ℕ) (ε : ℚ) (I : Row) :=
  (#(heads T f I) : ℚ)-(1+ε)*#I

def delta (T : Row) (f : ℕ → ℕ) (ε : ℚ) (I : Row) :=
  pi T f ε I - #(between T f I I)

lemma delta_enter (T f ε I) :
    delta T f ε I = (#(enters T f I) : ℚ)-(1+ε)*#I := by
  rw [delta,pi,heads_partition,Nat.cast_add];ring

lemma damage_eq (T f U e ε) :
    (damage T f U e : ℚ) = (2+ε)*#U+delta T f ε U+2*e := by
  rw [damage,delta_enter];push_cast;ring

def Cheap (T : Row) (f : ℕ → ℕ) (ε : ℚ) (q m : ℕ) (U : Row) (e : ℕ) :=
  q ≤ #U ∧ #U ≤ m ∧ (damage T f U e : ℚ) ≤ (2+ε)*#U

theorem necessary (ep : 0 ≤ ε) (cap : p ≤ 4) (size : #U ≤ m)
    (no : ¬Cheap T f ε q m U p) :
    -((1+ε)*q+8) ≤ delta T f ε U := by
  by_cases big : q ≤ #U
  · have v := lt_of_not_ge (fun w => no ⟨big,size,w⟩)
    rw [damage_eq T f U p ε] at v
    have b : (p:ℚ) ≤ 4 := by exact_mod_cast cap
    have : 0 ≤ (1+ε)*q := by positivity
    linarith
  have v : (#U:ℚ) ≤ q := Nat.cast_le.mpr (le_of_not_ge big)
  rw [delta_enter]
  linarith [mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ 1+ε),
    Nat.cast_nonneg (α:=ℚ) #(enters T f U)]

lemma enters_le (T f U W) :
    #(enters T f U) ≤ #(enters T f W)+#(W \ U)+#(heads T f (U \ W)) := by
  have sub : enters T f U ⊆ enters T f W ∪ (W \ U) ∪ heads T f (U \ W) := by
    intro x hx
    simp only [enters,heads,mem_union,mem_sdiff,mem_filter] at *
    tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

lemma delta_perturb (ep : 0 ≤ ε) (eu : ε ≤ 1) (T f U W) :
    delta T f ε U ≤ delta T f ε W + 3*width T f (W \ U) + width T f (U \ W) := by
  have sub : W ⊆ U ∪ (W \ U) := by
    intro x hx; simp only [mem_union,mem_sdiff];tauto
  have c : (#W:ℚ) ≤ #U+#(W \ U) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have v : (#(enters T f U):ℚ) ≤ #(enters T f W)+#(W \ U)+#(heads T f (U \ W)) := by
    exact_mod_cast enters_le T f U W
  rw [delta_enter,delta_enter,width,width]
  push_cast
  linarith [mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ 1+ε),
    mul_le_mul_of_nonneg_right eu (Nat.cast_nonneg (α:=ℚ) #(W \ U)),
    Nat.cast_nonneg (α:=ℚ) #(U \ W),Nat.cast_nonneg (α:=ℚ) #(heads T f (W \ U))]

lemma heads_union (d : Disjoint X Y) (T f) :
    #(heads T f (X ∪ Y))=#(heads T f X)+#(heads T f Y) := by
  have eq : heads T f (X ∪ Y)=heads T f X ∪ heads T f Y := by
    ext
    simp only [heads,mem_filter,mem_union];tauto
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h k => disjoint_left.mp d (mem_filter.mp h).2 (mem_filter.mp k).2

lemma inside_union (d : Disjoint X Y) (T f) :
    #(between T f (X ∪ Y) (X ∪ Y)) =
    #(between T f X X)+#(between T f X Y)+(#(between T f Y X)+#(between T f Y Y)) := by
  have g (I) : #(between T f I (X ∪ Y))=#(between T f I X)+#(between T f I Y) :=
    heads_union d (T ∩ I) f
  rw [← g,← g]
  have e : between T f (X ∪ Y) (X ∪ Y)=between T f X (X ∪ Y) ∪ between T f Y (X ∪ Y) := by
    ext
    simp only [between,mem_filter,mem_inter,mem_union];tauto
  rw [e,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h k => disjoint_left.mp d (mem_inter.mp (mem_filter.mp h).1).2
    (mem_inter.mp (mem_filter.mp k).1).2

theorem delta_union (d : Disjoint X Y) (T f ε) :
    delta T f ε (X ∪ Y)=delta T f ε X+delta T f ε Y-#(between T f X Y)-#(between T f Y X) := by
  unfold delta pi
  rw [heads_union d,inside_union d,card_union_of_disjoint d]
  push_cast;ring

theorem branch (d : Disjoint X Y) (low : -L ≤ delta T f ε (X ∪ Y))
    (target : pi T f ε Y ≤ -c*width T f Y+r) :
    (#(between T f X X):ℚ)+#(between T f X Y)+#(between T f Y X)+c*width T f Y-(r+L)
      ≤ pi T f ε X := by
  rw [delta_union d,delta,delta] at low
  linarith [Nat.cast_nonneg (α:=ℚ) #(between T f Y Y)]
end CycleLengths.Shorten
