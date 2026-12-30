import CycleLengths.BlockDensity
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι : Type*} {S B : Finset ι} {X Y Z : ι → ℕ} {i j : ι}

def earlier (o : Bool) (a b : ℕ) := if o then a<b else b<a

def nextCell (X Y Z : ι → ℕ) (o : Bool × Bool) (i j : ι) :=
  X i < X j ∧ earlier o.1 (Y i) (Y j) ∧ earlier o.2 (Z i) (Z j)

def Centre (S : Finset ι) (X Y Z : ι → ℕ) (i : ι) :=
  ∃ o, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    nextCell X Y Z o a b ∧ nextCell X Y Z o b i ∧
    nextCell X Y Z o i c ∧ nextCell X Y Z o c d

def climb (B : Finset ι) (R : ι → ι → Prop) : ℕ → ι → Prop
  | 0, _ => True
  | k+1, i => ∃ j ∈ B, R j i ∧ climb B R k j

lemma climb_code {R : ι → ι → Prop} {k : ℕ} (kp : 0<k)
    (cap : ∀ i ∈ B, ¬climb B R k i) :
    ∃ f : ι → Fin k, ∀ i ∈ B, ∀ j ∈ B, R i j → f i ≠ f j := by
  classical
  have v (i : ι) (h : i ∈ B) : ∃ n, ¬climb B R (n+1) i :=
    ⟨k-1,by rw [Nat.sub_add_cancel kp];exact cap _ h⟩
  have up (i : ι) (h : i ∈ B) : Nat.find (v i h) < k := by
    have := Nat.find_min' (v i h) (m:=k-1) (by rw [Nat.sub_add_cancel kp];exact cap _ h)
    omega
  refine ⟨fun i => if h : i ∈ B then ⟨Nat.find (v i h),up i h⟩ else ⟨0,kp⟩,?_⟩
  intro i hi j hj r eq
  simp only [dif_pos hi,dif_pos hj,Fin.mk.injEq] at eq
  have path : climb B R (Nat.find (v i hi)) i := by
    generalize z : Nat.find (v i hi) = m
    cases m with
    | zero => trivial
    | succ l => exact not_not.mp (Nat.find_min (v i hi) (m:=l) (by omega))
  apply Nat.find_spec (v j hj)
  exact ⟨i,hi,r,by rwa [← eq]⟩

lemma record {B : Finset ι} (sub : B ⊆ S) (bad : ∀ i ∈ B, ¬Centre S X Y Z i) :
    ∃ f : ι → (Bool × Bool → Fin 4), ∀ i ∈ B, ∀ j ∈ B,
      f i=f j → X i=X j ∨ Y i=Y j ∨ Z i=Z j := by
  have code (o : Bool × Bool) :
      ∃ f : ι → Fin 4, ∀ i ∈ B, ∀ j ∈ B, nextCell X Y Z o i j → f i ≠ f j := by
    apply climb_code (by decide)
    intro d hd h
    obtain ⟨c,hc,cd,i,hi,ic,b,hb,bi,a,ha,ab,_⟩ := h
    exact bad i hi ⟨o,a,sub ha,b,sub hb,c,sub hc,d,sub hd,ab,bi,ic,cd⟩
  choose g spec using code
  refine ⟨fun i o => g o i,?_⟩
  have step (i) (hi : i ∈ B) (j) (hj : j ∈ B) (l : X i<X j)
      (y : Y i ≠ Y j) (z : Z i ≠ Z j) (eq : (fun o => g o i)=(fun o => g o j)) : False := by
    let o := (decide (Y i < Y j),decide (Z i < Z j))
    apply spec o i hi j hj _ (congrFun eq o)
    refine ⟨l,?_,?_⟩ <;> simp only [earlier,o,decide_eq_true_eq] <;> split <;> omega
  intro i hi j hj eq
  by_contra! h
  rcases lt_or_gt_of_ne h.1 with lt|lt
  · exact step i hi j hj lt h.2.1 h.2.2 eq
  exact step j hj i hi lt h.2.1.symm h.2.2.symm eq.symm

/-- Cover the bad triples of cells without deleting witnesses from the relation. -/
theorem bad_choices (S : Finset ι) (X Y Z : ι → ℕ) :
    ∃ E : Row, #E ≤ 3*4^4 ∧
      ∀ i ∈ S, X i ∉ E → Y i ∉ E → Z i ∉ E → Centre S X Y Z i := by
  classical
  let B := S.filter fun i => ¬Centre S X Y Z i
  obtain ⟨f,rule⟩ := record (filter_subset (s:=S) (p:=fun i => ¬Centre S X Y Z i))
    (fun _ h => (mem_filter.mp h).2)
  let A := B.image f
  have select (b) : ∃ W : Row, #W ≤ 3 ∧
      ∀ i ∈ B, f i=b → X i ∈ W ∨ Y i ∈ W ∨ Z i ∈ W := by
    by_cases h : b ∈ A
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      refine ⟨{X j,Y j,Z j},?_,?_⟩
      · exact (card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (by simp)))
      intro i hi eq
      rcases rule i hi j hj eq with e|e|e <;> simp [e]
    exact ⟨∅,by simp,fun i hi eq => False.elim (h (mem_image.mpr ⟨i,hi,eq⟩))⟩
  choose W size hit using select
  refine ⟨A.biUnion W,?_,?_⟩
  · have z := card_le_univ A
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at z
    exact (card_biUnion_le_card_mul A W 3 (fun i _ => size i)).trans (by omega)
  intro i hi x y z
  by_contra no
  have h : i ∈ B := mem_filter.mpr ⟨hi,no⟩
  have u : W (f i) ⊆ A.biUnion W := subset_biUnion_of_mem W (mem_image_of_mem _ h)
  rcases hit _ i h rfl with v|v|v
  · exact x (u v)
  · exact y (u v)
  exact z (u v)
end CycleLengths.Shorten
