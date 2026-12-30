import CycleLengths.PackingChoice
namespace CycleLengths.Shorten
open Finset Mesh
variable {n q e : ℕ}

def unitWidth (n q : ℕ) := (n-1)/q+1

lemma unit_small (_p : 0<q) (f : q ≤ n) : q*unitWidth n q ≤ 2*n := by
  rw [unitWidth,Nat.mul_add,Nat.mul_one]
  have := Nat.mul_div_le (n-1) q
  omega

lemma unit_large (p : 0<q) : n ≤ q*unitWidth n q := by
  have := Nat.lt_mul_div_succ (n-1) p
  unfold unitWidth;omega

lemma unit_pos (n q : ℕ) : 0<unitWidth n q := Nat.succ_pos _

lemma unit_decreases (p : 0<q) (u : q ≤ e) (n : ℕ) : unitWidth n e ≤ unitWidth n q :=
  Nat.succ_le_succ (Nat.div_le_div_left u p)

lemma unit_quarter (p : 0<q) (u : 4*q ≤ e) (h : e ≤ n) :
    2*unitWidth n e ≤ unitWidth n q := by
  have v := (Nat.mul_le_mul_right (unitWidth n e) u).trans (unit_small (by omega) h)
  apply Nat.le_of_mul_le_mul_left _ p
  linarith [unit_large (n:=n) p]

namespace Plan
variable {p d a b j : ℕ}

def tile (z : ℕ) := 4*z
def cover (z : ℕ) := (tile z+1)^3*(3*4^4)
def pre (d z : ℕ) := tile z*(2*d*cover z+1)
def groups (d z : ℕ) := (tile z+1)^2*(pre d z+1)^2
def root (d z : ℕ) := d*(groups d z+1)+1
def count (d z : ℕ) := root d z ^ 2
def charge (d z : ℕ) := (tile z+1)^2*(3*pre d z)+3*count d z
def nextSize (d z : ℕ) := pre d z*(10*d*charge d z+1)

def seq (p d : ℕ) : ℕ → ℕ
  | 0 => p
  | i+1 => nextSize d (seq p d i)

def endSize (p d : ℕ) := seq p d (8*d)

lemma ascend (d z : ℕ) :
    4*z=tile z ∧ tile z ∣ pre d z ∧ pre d z ∣ nextSize d z ∧
    tile z ≤ pre d z ∧ pre d z ≤ nextSize d z := by
  exact ⟨rfl,dvd_mul_right _ _,dvd_mul_right _ _,Nat.le_mul_of_pos_right _ (Nat.succ_pos _),
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩

lemma step (p d i : ℕ) :
    seq p d i ≤ seq p d (i+1) ∧ seq p d i ∣ seq p d (i+1) ∧
    pre d (seq p d i) ∣ seq p d (i+1) := by
  rw [seq]
  obtain ⟨h,x,y,u,v⟩ := ascend d (seq p d i)
  exact ⟨by omega,dvd_trans (dvd_mul_left _ 4) (dvd_trans x y),y⟩

lemma later (p d : ℕ) (ab : a ≤ b) :
    seq p d a ≤ seq p d b ∧ seq p d a ∣ seq p d b := by
  induction b, ab using Nat.le_induction with
  | base => exact ⟨le_rfl,dvd_refl _⟩
  | succ b _ ih =>
    exact ⟨ih.1.trans (step p d b).1,dvd_trans ih.2 (step p d b).2.1⟩

lemma first (p d a : ℕ) : p ≤ seq p d a ∧ p ∣ seq p d a := later p d (Nat.zero_le a)

lemma valid (pos : 0<p) (ja : j<8*d) :
    let z := seq p d j
    0<z ∧ 4*z=tile z ∧ tile z ≤ pre d z ∧ pre d z ≤ seq p d (j+1) ∧
    seq p d (j+1) ≤ endSize p d ∧ p ∣ tile z ∧ tile z ∣ pre d z ∧ pre d z ∣ endSize p d := by
  let z := seq p d j
  obtain ⟨a,b,_,c,e⟩ := ascend d z
  have u := later p d (show j+1 ≤ 8*d from ja)
  have v := first p d j
  exact ⟨pos.trans_le v.1,a,c,e,u.1,dvd_trans v.2 (dvd_mul_left _ 4),b,
    dvd_trans (step p d j).2.2 u.2⟩

def build (p d n : ℕ) : Ladder where
  outer := ticks n p
  fine := ticks n (endSize p d)
  k := 8*d
  scale i := unitWidth n (seq p d i)
  tile i := ticks n (tile (seq p d i))
  pre i := ticks n (pre d (seq p d i))
  final i := ticks n (count d (seq p d i))
  w i := unitWidth n (tile (seq p d i))
  t i := unitWidth n (pre d (seq p d i))

lemma refine_ticks (hp : 0<p) (hq : 0<q) (step : p ∣ q) (n : ℕ) :
    Finer n (ticks n p) (ticks n q) := fun _ a _ b => refinement hp hq step a b

theorem fits (hp : 0<p) (hd : 0<d) (h : endSize p d ≤ n) :
    (build p d n).Fits n d := by
  have e : 0<endSize p d := hp.trans_le (first p d _).1
  refine ⟨Nat.mul_pos (by decide) hd,le_rfl,?_,narrow e n,?_,?_,?_,?_,?_,?_⟩
  · exact fun a _ => unit_decreases (hp.trans_le (first p d a).1) (step p d a).1 n
  all_goals
    intro a ha
    change a<8*d at ha
    obtain ⟨u,v,w,l,m,c,t,z⟩ := valid hp ha
  · exact refine_ticks hp (by omega) c n
  · exact refine_ticks (by omega) (by omega) t n
  · exact refine_ticks (by omega) e z n
  · exact narrow (by omega) _
  · exact narrow (by omega) _
  have g := unit_quarter u v.le (w.trans (l.trans (m.trans h)))
  have f := unit_quarter u (v.le.trans (w.trans l)) (m.trans h)
  dsimp only [build]
  omega
end Plan
end CycleLengths.Shorten
