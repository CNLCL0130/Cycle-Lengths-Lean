import CycleLengths.OuterGrid
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι : Type*} [DecidableEq ι] {S A B : Finset ι} {n d p q r : ℕ} {X Y : ι → ℕ}
  {M E : Row}

def freeSides (A : Finset ι) (B : ι → BoxName) (X : ι → ℕ) (M : Row) :=
  ∀ i ∈ A, ∀ j ∈ A, B i=B j → ∀ t ∈ M, X i ≤ t → t ≤ X j → False

omit [DecidableEq ι] in
lemma free_of_grid {B : ι → BoxName} {D : Row}
    (safe : ∀ i ∈ A, level D (X i) ∉ M.image (level D))
    (same : ∀ i ∈ A, ∀ j ∈ A, B i=B j → level D (X i)=level D (X j)) :
    freeSides A B X M := by
  intro i hi j hj e t ht u v
  have g := level_mono D u
  have h := level_mono D v
  exact safe i hi (mem_image.mpr ⟨t,ht,le_antisymm (h.trans (same i hi j hj e).ge) g⟩)

def room (k d : ℕ) := 1000*d*(k+1)

def BoxPacking (S : Finset ι) (X Y : ι → ℕ) (M : Row) (n d r k : ℕ) :=
  d ≤ k ∧ ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ d*#(S \ (A ∪ B)) ≤ 9*n ∧
    (∀ i ∈ B, room k d*(Y i-X i)<n) ∧
    ∃ G : ι → BoxName, Sorted A X Y G (ticks n k) #(A.image G) r ∧
      (d*(#(A.image G)+1))^2 ≤ k ∧ freeSides A G X M ∧ freeSides A G Y M

namespace Plan

def cutoff (p d : ℕ) := room (maxCount p d) d + 1

def Abundant (S : Finset ι) (X Y : ι → ℕ) (M E : Row) (n d r p : ℕ) :=
  ∃ A ⊆ S, Screened A X Y (ticks n p) (ticks n (endSize p d)) M E r n d ∧
    n ≤ d*#((build p d n).available A X Y)

theorem dichotomy (m : Matching S X Y n) (le : ∀ i ∈ S, X i ≤ Y i)
    (hp : 0<p) (hd : 0<d) (marks : 2*d*#M ≤ p) (safe : d*#E ≤ n)
    (margin : d*endSize p d*(2*r+1) ≤ n)
    (band : d*#(linkBand n p (cutoff p d) S (fun i => Y i-X i)) ≤ n) :
    (∃ k ≤ maxCount p d, BoxPacking S X Y M n d r k) ∨ Abundant S X Y M E n d r p := by
  have h0 : endSize p d ≤ d*endSize p d := Nat.le_mul_of_pos_left _ hd
  have h1 := (Nat.le_mul_of_pos_right (d*endSize p d) (Nat.succ_pos (2*r))).trans margin
  have h := h0.trans h1
  have pr : p ≤ n := (first p d _).1.trans h
  have rad : endSize p d*r ≤ n := (Nat.mul_le_mul h0 (by omega)).trans margin
  have mr := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d (ticks_bound n (endSize p d)))).trans margin
  obtain ⟨A,s,B,t,e,c,z,b⟩ := outer_choice m le hp marks pr mr band E
  by_cases big : n ≤ d*#((build p d n).available A X Y)
  · exact .inr ⟨A,s,z,big⟩
  obtain ⟨k,l,j,T,u,f,G,o,v,g⟩ := sort hp hd h rad (m.sub s) z.long
  refine .inl ⟨k,j,l,T,Subset.trans u s,B,t,e.mono_left u,?_,?_,G,o,v,?_,?_⟩
  · rw [take_short s t e u,Nat.mul_add]
    omega
  · intro i hi
    have a : room k d ≤ cutoff p d :=
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ j)).trans (Nat.le_succ _)
    exact (Nat.mul_le_mul_right _ a).trans_lt (b _ hi)
  · exact free_of_grid (D:=ticks n p) (fun _ hi => (z.safe _ (u hi)).2.2.1)
      (fun _ hi _ hj eq => (g _ hi _ hj eq).1)
  exact free_of_grid (D:=ticks n p) (fun _ hi => (z.safe _ (u hi)).2.2.2)
    (fun _ hi _ hj eq => (g _ hi _ hj eq).2)

theorem finite_choice (ι : Type*) [DecidableEq ι] (d m a : ℕ) (hd : 0<d) :
    ∃ Q : Row, ∀ n r : ℕ, 0<n → ∀ S : Finset ι, ∀ X Y : ι → ℕ, Matching S X Y n →
    (∀ i ∈ S, X i ≤ Y i) → ∀ M E : Row, #M ≤ m → d*#E ≤ n →
    d*(Q.sup (fun p => endSize p d))*(2*r+1) ≤ n →
    ∃ p ∈ Q, a<p ∧ ((∃ k ≤ maxCount p d, BoxPacking S X Y M n d r k) ∨
      Abundant S X Y M E n d r p) := by
  obtain ⟨Q,h,w⟩ := refine_line ι 1 d 0 (a+2*d*m) (fun p => cutoff p d) (fun _ => Nat.succ_pos _)
  refine ⟨Q,?_⟩
  intro n r hn S X Y m₀ le M E small safe margin
  have cap : #S ≤ n := by
    have y : S.image X ⊆ range n := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (m₀.fit _ hj).1
    simpa only [card_image_of_injOn m₀.inj,card_range] using card_le_card y
  obtain ⟨p,hp,_,_,_,_,_,t⟩ := w n hn ∅ (by simp) S (fun i => Y i-X i) cap
  have z := (h _ hp).1
  have := Nat.mul_le_mul_left (2*d) small
  have b : endSize p d ≤ Q.sup (fun p => endSize p d) := le_sup (f:=fun p => endSize p d) hp
  exact ⟨p,hp,by omega,dichotomy m₀ le (by omega) hd (by omega) safe
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)).trans margin) t⟩
end Plan
end CycleLengths.Shorten
