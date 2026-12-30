import CycleLengths.Marking

/-! Dependencies of the stability argument. MarkedEstimates and PlainEstimates
are proved in MarkedEstimates and PlainEstimates. They isolate the two applications of
the path counting and shortening lemmas, including the transfer back to C. -/
namespace CycleLengths
open Finset SimpleGraph
universe u

/-- The two cuts. R and L ignore the surviving leaves of the first centre.
Those b leaves contribute on opposite sides for the two cuts. -/
def MarkedData (n total first discarded marked err : ℕ) : Prop :=
  ∃ u long p q K R L b : ℕ,
    long+p ≤ total ∧ long+q ≤ total ∧ u ≤ 2*long + err ∧
    n ≤ K+R+L+b+discarded+marked+2*u+err ∧
    first ≤ b+u+1 ∧
    K+2*max (R+b) L ≤ 6*p+err ∧
    K+2*max R (L+b) ≤ 6*q+err

def PlainData (n total num err : ℕ) : Prop :=
  ∃ u long p K nu : ℕ, long+p ≤ total ∧ u ≤ 2*long + err ∧
    n ≤ K+2*u+err ∧ K ≤ 6*p+err ∧ K ≤ 5*p+nu+err ∧ nu ≤ num+err

def MarkedEstimates : Prop :=
  ∀ d : ℕ, 0 < d → ∀ k : ℕ, ∃ t N : ℕ, 0 < t ∧
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (n : ℕ),
    Fintype.card V = n → N ≤ n →
    ∀ (C : RingOrder G n) (F : C.Forest) (z : ℕ) (M O : Finset ℕ),
      M ⊆ F.centres → O ⊆ F.centres \ M → z ∈ M → #M ≤ k →
      (∀ i ∈ F.centres, i ∉ M → i ∉ O → F.size i ≤ n/t) →
      MarkedData n #(spectrum G) (F.size z) (∑ i ∈ O, F.size i) #M (n/d)

def PlainEstimates : Prop :=
  ∀ d : ℕ, 0 < d → ∃ t N : ℕ, 0 < t ∧
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (n : ℕ),
    Fintype.card V = n → N ≤ n →
    ∀ (C : RingOrder G n) (F : C.Forest),
      (∀ i ∈ F.centres, F.size i ≤ n/t) →
      ∃ A, C.Many A ∧ PlainData n #(spectrum G) #A (n/d)

lemma marked_inequality {n total first discarded marked err : ℕ}
    (data : MarkedData n total first discarded marked err)
    (h1 : discarded ≤ err) (h2 : marked ≤ err) (h3 : 1 ≤ err)
    (bound : total ≤ ceil6 n + err) : first ≤ 32 * err := by
  obtain ⟨u,l,p,q,K,R,L,b,a,c,d,e,f,g,h⟩ := data
  have cs := ceil6_spec n
  have i : K+2*(R+b) ≤ 6*p+err := by omega
  have j : K+2*(L+b) ≤ 6*q+err := by omega
  omega

lemma plain_inequality {n total num err : ℕ} (data : PlainData n total num err)
    (h : 1 ≤ err) (bound : total ≤ ceil6 n + err) : ceil6 n ≤ num + 64 * err := by
  obtain ⟨u,l,p,K,nu,a,b,c,d,e,f⟩ := data
  have := ceil6_spec n
  omega

lemma div_scale (n a b : ℕ) (hb : 0 < b) : a * (n/(a*b)) ≤ n/b := by
  apply (Nat.le_div_iff_mul_le hb).mpr
  rw [Nat.mul_right_comm, Nat.mul_comm a b, Nat.mul_comm b a]
  exact Nat.mul_div_le _ _

lemma small_stars (marked : MarkedEstimates.{u}) (t : ℕ) (ht : 0<t) :
    ∃ N : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (n : ℕ),
    Fintype.card V = n → N ≤ n → #(spectrum G) ≤ ceil6 n + n/(32*t) →
    ∀ (C : RingOrder G n) (F : C.Forest), ∀ i ∈ F.centres, F.size i ≤ n/t := by
  let d := 32*t
  have hd : 0 < d := by unfold d;omega
  choose f N spec using marked d hd
  let K := cap f d 1
  let H := (range (K+1)).sup N
  refine ⟨max ((K+1)*d) H,?_⟩
  intro V _ G n order hn upper C F i hi
  obtain ⟨z,hz,big⟩ := exists_max_image F.centres F.size ⟨i,hi⟩
  have capBound : K+1 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have pos : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega : 0 < K+1) hd) (by omega)
  obtain ⟨k,hk,M,ms,O,os,zm,count,loss,small⟩ := mark_split f (fun j => (spec j).1)
    n d pos hd F.centres F.size F.mass z hz
  change k ≤ K at hk
  have le : N k ≤ H := le_sup (f := N) (mem_range.mpr (show k<K+1 by omega))
  have data := (spec k).2 V G n order (by omega) C F z M O ms os zm count small
  have b := marked_inequality data loss (by omega) (by omega) upper
  exact (big i hi).trans (b.trans (div_scale n 32 t ht))

theorem stability_of_estimates (marked : MarkedEstimates.{u}) (plain : PlainEstimates.{u}) :
    Stability.{u} := by
  intro d hd
  obtain ⟨t,N,ht,H⟩ := plain (64*d) (by omega)
  obtain ⟨M,Q⟩ := small_stars marked t ht
  let e := max (64*d) (32*t)
  have ep : 0 < e := by unfold e;omega
  refine ⟨e,max (max M N) e,ep,?_⟩
  intro V _ G _ n hn deg upper C
  classical
  obtain ⟨F⟩ := C.forest rfl deg
  have bound : #(spectrum G) ≤ ceil6 n + n/(32*t) :=
    upper.trans (Nat.add_le_add_left (Nat.div_le_div_left (le_max_right _ _) (by omega)) _)
  have small := Q V G n rfl (by omega) bound C F
  obtain ⟨A,ha,dat⟩ := H V G n rfl (by omega) C F small
  have b : #(spectrum G) ≤ ceil6 n + n/(64*d) :=
    upper.trans (Nat.add_le_add_left (Nat.div_le_div_left (le_max_left _ _) (by omega)) _)
  have pos : 1 ≤ n/(64*d) := (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr
    (by unfold e at hn;omega)
  exact ⟨A,ha,(plain_inequality dat pos b).trans (Nat.add_le_add_left (div_scale n 64 d hd) _)⟩

theorem main_of_estimates (marked : MarkedEstimates.{u}) (plain : PlainEstimates.{u}) :
    Theorem1.{u} ∧ Theorem2.{u} := by
  have th := theorem2_of_stability (stability_of_estimates marked plain)
  exact ⟨theorem1_of_theorem2 th, th⟩
end CycleLengths
