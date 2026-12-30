import CycleLengths.LadderSpec
namespace CycleLengths.Shorten.Plan
open Finset Mesh
variable {ι : Type*} {S : Finset ι} {X Y : ι → ℕ} {n d p r z j : ℕ}

lemma pre_gain (pos : 0<z) (d : ℕ) : 2*d*cover z ≤ pre d z :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0<4) pos))

lemma next_gain (pos : 0<z) (d : ℕ) : 10*d*charge d z ≤ nextSize d z := by
  have h := ascend d z
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))

lemma bound_cells (pos : 0<z) (h : pre d z ≤ n) :
    d*cellCost (ticks n (tile z)) (unitWidth n (pre d z)) ≤ n := by
  have v : (#(ticks n (tile z))+1)^3*(3*4^4) ≤ cover z :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ (ticks_bound _ _)) _)
  have e := ascend d z
  have w := ((Nat.mul_le_mul_left (2*d) v).trans (pre_gain pos d))
  have y := (Nat.mul_le_mul_right (unitWidth n (pre d z)) w).trans (unit_small (by omega) h)
  rw [Nat.mul_assoc 2 d, Nat.mul_assoc 2, Nat.mul_assoc d] at y
  unfold cellCost;omega

lemma bound_cuts (pos : 0<z) (h : nextSize d z ≤ n)
    (radius : r ≤ unitWidth n (nextSize d z)) :
    d*cutLoss (ticks n (tile z)) (ticks n (pre d z)) (ticks n (count d z))
       (unitWidth n (nextSize d z)) r ≤ n := by
  have e := ascend d z
  let b := unitWidth n (nextSize d z)
  let Q := (#(ticks n (tile z))+1)^2*(3*#(ticks n (pre d z)))+3*#(ticks n (count d z))
  have q : Q ≤ charge d z :=
    Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ (ticks_bound _ _)) _)
      (Nat.mul_le_mul_left 3 (ticks_bound _ _))) (Nat.mul_le_mul_left 3 (ticks_bound _ _))
  have w := (Nat.mul_le_mul_left (10*d) q).trans (next_gain pos d)
  have y := (Nat.mul_le_mul_right b w).trans (unit_small (by omega) h)
  have bp : 0<b := unit_pos _ _
  have l : 2*(b+r)+1 ≤ 5*b := by change r ≤ b at radius;omega
  change d*(Q*(2*(b+r)+1)) ≤ n
  apply (Nat.mul_le_mul_left d (Nat.mul_le_mul_left Q l)).trans
  linarith

theorem cost (hp : 0<p) (hj : j<8*d) (h : endSize p d ≤ n) (rad : endSize p d*r ≤ n) :
    d*(build p d n).loss j r ≤ 2*n := by
  obtain ⟨u,v,w,l,m,_⟩ := valid hp hj
  have small : r ≤ unitWidth n (seq p d (j+1)) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<seq p d (j+1) by omega)
    exact ((Nat.mul_le_mul_right r m).trans rad).trans (unit_large (by omega))
  have a := bound_cells u (l.trans (m.trans h))
  have b := bound_cuts u (d:=d) (n:=n) (r:=r) (m.trans h) small
  rw [Ladder.loss,Nat.mul_add]
  exact (Nat.add_le_add a b).trans (by omega)

lemma limits (d n z : ℕ) :
    d*(boxLimit (ticks n (tile z)) (ticks n (pre d z))+1) ≤ root d z ∧
    d ≤ count d z ∧ 0<count d z := by
  have h : boxLimit (ticks n (tile z)) (ticks n (pre d z)) ≤ groups d z :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ (ticks_bound _ _)) _)
      (Nat.pow_le_pow_left (Nat.succ_le_succ (ticks_bound _ _)) _)
  have e : d<root d z := Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have f : root d z ≤ count d z := by
    rw [count,pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact ⟨(Nat.mul_le_mul_left _ (Nat.succ_le_succ h)).trans (Nat.le_succ _),e.le.trans f,
    (Nat.zero_le _).trans_lt (e.trans_le f)⟩

def maxCount (p d : ℕ) := (range (8*d)).sup (fun i => count d (seq p d i))

theorem sort [DecidableEq ι] (hp : 0<p) (hd : 0<d) (h : endSize p d ≤ n)
    (rad : endSize p d*r ≤ n) (m : Matching S X Y n)
    (long : ∀ i ∈ S, level (ticks n p) (X i)<level (ticks n p) (Y i)) :
    ∃ k, d ≤ k ∧ k ≤ maxCount p d ∧
    ∃ A ⊆ S, d*#(S \ A) ≤ d*#((build p d n).available S X Y)+3*n ∧
    ∃ B : ι → BoxName, Sorted A X Y B (ticks n k) #(A.image B) r ∧
      (d*(#(A.image B)+1))^2 ≤ k ∧
      ∀ i ∈ A, ∀ j ∈ A, B i=B j →
        level (ticks n p) (X i)=level (ticks n p) (X j) ∧
        level (ticks n p) (Y i)=level (ticks n p) (Y j) := by
  obtain ⟨a,ha,A,s,l,g⟩ := Ladder.packing_choice (fits hp hd h) hd m long r
  change a<8*d at ha
  let B := boxNames X Y (ticks n (tile (seq p d a))) (ticks n (pre d (seq p d a)))
  have b := limits d n (seq p d a)
  have c := cost hp ha h rad
  refine ⟨count d (seq p d a),b.2.1,le_sup (f:=fun i => count d (seq p d i)) (mem_range.mpr ha),
    A,s,?_,B,⟨le_rfl,g.pairs,g.outside,g.inside⟩,?_,?_⟩
  · have v := Nat.mul_le_mul_left d l
    rw [Nat.mul_add,Nat.mul_add] at v
    have e := card_le_card (show S.image X ⊆ range n from by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (m.fit _ hi).1)
    rw [card_image_of_injOn m.inj,card_range] at e
    have := Nat.mul_div_le #S d
    omega
  · exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left d (Nat.succ_le_succ g.groups)).trans b.1) 2
  intro i hi j hj e
  have f := (fits hp hd h).first a ha
  have q := (square_status e).1
  exact ⟨f _ (m.fit _ (s hi)).1 _ (m.fit _ (s hj)).1 (congrArg Prod.fst q),
    f _ (m.fit _ (s hi)).2 _ (m.fit _ (s hj)).2 (congrArg Prod.snd q)⟩
end CycleLengths.Shorten.Plan
