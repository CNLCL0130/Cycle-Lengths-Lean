import CycleLengths.TwoScales
namespace CycleLengths.Shorten
open Finset Mesh Raise
open scoped Pointwise
variable {n i j w k m r p q d c : ℕ} {s t : Stock} {T M H S W D F A B Z : Row}
    {f : ℕ → ℕ}

inductive Built (n : ℕ) (T : Row) (f : ℕ → ℕ) (M : Row) : ℕ → Stock → Prop
  | start : Built n T f M 0 (initial n M)
  | next {i s t w H} : Built n T f M i s → Added n T f w s t H → Built n T f M (i+1) t

lemma Built.sound (u : Built n T f M i s) : Sound n T f M s := by
  induction u with
  | start => exact initial_sound _ _ _ _
  | next _ z h => exact z.sound h

lemma Built.size (u : Built n T f M i s) : #s.marks ≤ #M+6*i ∧ #s.allowed ≤ 4*i := by
  induction u with
  | start => simp [initial]
  | next _ z h =>
    have := z.numbers
    omega

def rounds (d c : ℕ) := 6*(48*d)*d*c
def allowance (n d : ℕ) := n/(6*d)

def Progress (n : ℕ) (T : Row) (f : ℕ → ℕ) (M : Row) (d c i : ℕ) (s : Stock) :=
  Built n T f M (i+1) s ∧ width T f s.used ≤
    3*allowance (n+1) d + 3*i*allowance (n+1) (d*(rounds d c+1))

lemma Progress.bound (u : Progress n T f M d c i s) (h : i ≤ rounds d c) :
    d*width T f s.used ≤ n+1 := by
  have a := Nat.mul_div_le (n+1) (6*d)
  have b := Nat.mul_div_le (n+1) (6*(d*(rounds d c+1)))
  have z := Nat.mul_le_mul_right (allowance (n+1) (d*(rounds d c+1)))
    (Nat.mul_le_mul_left 3 (h.trans (Nat.le_succ _)))
  have e := Nat.mul_le_mul_left d (u.2.trans (Nat.add_le_add_left z _))
  unfold allowance at e
  linarith

lemma Progress.next (u : Progress n T f M d c i s)
    (v : Added n T f w s t H) (small : w ≤ allowance (n+1) (d*(rounds d c+1))) :
    Progress n T f M d c (i+1) t := by
  refine ⟨u.1.next v,?_⟩
  have e := u.2
  have z := v.numbers.2.2.1
  linarith

lemma first_progress (v : Added n T f w (initial n M) t H)
    (small : w ≤ allowance (n+1) d) (large : 2*(n+1) ≤ c*#H) :
    Progress n T f M d c 0 t ∧ n+1 ≤ c*#t.sums := by
  have z := v.numbers.2.2.1
  have e := v.numbers.2.2.2
  simp [initial,width,heads] at z
  have eq : t.sums=H := by change t.sums = (0 : Row)+H at e; rwa [zero_add] at e
  rw [eq]
  exact ⟨⟨Built.start.next v,by simp [width,heads];omega⟩,by omega⟩

lemma shift_inside (S H : Row) (h : i ∈ H) : slide i S ⊆ S+H := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_add.mpr ⟨y,hy,i,h,Nat.add_comm _ _⟩

lemma Progress.supplies {K : ℕ} (u : Progress n Z f M d c i s)
    (v : ReadyAt s Z f p d r (n+1) A B T) (m : Arrows (n+1) Z f)
    (cap : ∀ i, #(heads Z f {i}) ≤ r) (hp : 0<p) (up : scaleEnd p d ≤ K)
    (a : Wired (basePath n (arrowsE Z f)) Z f)
    (small : unitWidth (2*(n+1)) p+r ≤ allowance (n+1) (d*(rounds d c+1)))
    (big : tax K d * (10*(r+1)) ≤ 2*(n+1)) :
    Supplies Stock.sums (Progress n Z f M d c) (unitWidth (2*(n+1)) K) (48*d) i s := by
  obtain ⟨one,E,gen,bound,size⟩ := v.steps m cap hp up u.1.sound a small big
  refine ⟨_,_,_,unit_decreases (scale_size hp d).1 up _,one,gen,bound,size,?_⟩
  intro x y z
  obtain ⟨k,h,t,H,l,r,s'⟩ := z
  refine ⟨t,u.next l h,0,?_⟩
  rw [l.numbers.2.2.2]
  simpa [slide] using union_subset (shift_inside s.sums H r) (shift_inside s.sums H s')

lemma room_fits (low : 100*d<p) (up : p*(r+1) ≤ n) (dp : 0<d) :
    unitWidth (2*n) p+r ≤ allowance n d := by
  have hp : 0<p := by omega
  have pn : p ≤ 2*n := (Nat.le_mul_of_pos_right p (show 0<r+1 by omega)).trans (by omega)
  have a := unit_small hp pn
  have b := Nat.mul_le_mul_right (unitWidth (2*n) p+r) low.le
  apply (Nat.le_div_iff_mul_le (show 0<6*d by omega)).mpr
  linarith
end CycleLengths.Shorten
