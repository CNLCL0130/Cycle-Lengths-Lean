import CycleLengths.TallRise
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}

def coefficient (L : ℕ) := 40*L*L

lemma dilation_error {u k e i j : ℕ} {D v : ℚ}
    (pl : 1 ≤ L) (pt : 1 ≤ t) (av : v ≤ (L:ℚ)*t) (sz : u ≤ 4*(2*L*(e+t))+2)
    (cost : L*D ≤ -(j:ℚ)+v+L*((e:ℚ)+u)-k)
    (wide : i ≤ 2*k+j+e+u) :
    2*L*D ≤ -(i:ℚ)+(coefficient L:ℚ)*(e+t) := by
  have p : (1:ℚ) ≤ L := by exact_mod_cast pl
  have q : (1:ℚ) ≤ t := by exact_mod_cast pt
  have a : (u:ℚ) ≤ 4*(2*L*((e:ℚ)+t))+2 := by exact_mod_cast sz
  have b : (i:ℚ) ≤ 2*k+j+e+u := by exact_mod_cast wide
  have c := Nat.cast_nonneg (α:=ℚ) e
  have l : 0 ≤ (L:ℚ) := by positivity
  have m := mul_le_mul_of_nonneg_right p (add_nonneg c (Nat.cast_nonneg (α:=ℚ) t))
  have o := mul_le_mul_of_nonneg_left m l
  have z := mul_le_mul_of_nonneg_left q l
  have h := mul_le_mul_of_nonneg_left a l
  unfold coefficient
  push_cast
  linarith [mul_nonneg l c,Nat.cast_nonneg (α:=ℚ) j]

lemma Solo.both (s : Board n H σ) (q : Solo H σ F S ε r w L u v)
    (ep : 0 ≤ ε) (sl : Slack r w L t u v) (a : x ∈ S) (b : y ∈ S) :
    2*L*debt H σ ε (Icc x y ∪ band (σ x) (σ y)) ≤
      -(#(Icc x y):ℚ)+(coefficient L:ℚ)*((excess F w x y:ℚ)+t) := by
  obtain ⟨cost,wide⟩ := q.paid s ep sl.pos a b (fun _ k l h => q.outside s ep sl a b k l h)
  exact dilation_error sl.pos ((Nat.succ_le_succ (Nat.zero_le r)).trans sl.count)
    sl.error (cuts_size _ _ _) cost wide

def negative (H : Row) (σ : ℕ → ℕ) (ε : ℚ) (L b x y : ℕ) :=
  4*L*debt H σ ε (band x y ∪ band (σ x) (σ y)) ≤ -(b:ℚ)

lemma negative.symm (z : negative H σ ε L b x y) : negative H σ ε L b y x := by
  unfold negative;rw [band_symm y x,band_symm (σ y)];exact z

lemma negative.flip (s : Board n H σ) (z : negative H σ ε L b x y) :
    negative H σ ε L b (σ x) (σ y) := by
  unfold negative
  rw [s.inv,s.inv,union_comm]
  exact z

lemma Solo.negative (s : Board n H σ) (q : Solo H σ F S ε r w L u v)
    (ep : 0 ≤ ε) (sl : Slack r w L t u v) (a : x ∈ S) (c : y ∈ S)
    (far : x+b ≤ y) (p : 4*coefficient L*(4*w+2+t) ≤ b)
    (good : 4*coefficient L*#(Icc x y ∩ F) ≤ #(Icc x y)) :
    negative H σ ε L b x y := by
  have z := q.both s ep sl a c
  have g : (b:ℚ) ≤ #(Icc x y) := Nat.cast_le.mpr (by rw [Nat.card_Icc];omega)
  have h : 4*(coefficient L:ℚ)*(4*w+2+t) ≤ b := by exact_mod_cast p
  have l : 4*(coefficient L:ℚ)*#(Icc x y ∩ F) ≤ #(Icc x y) := by exact_mod_cast good
  unfold CycleLengths.Shorten.negative
  rw [band_oriented (show x ≤ y by omega)]
  unfold excess at z
  push_cast at z
  linarith
end CycleLengths.Shorten
