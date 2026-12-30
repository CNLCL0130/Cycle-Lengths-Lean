import CycleLengths.RealFrame
namespace CycleLengths.Shorten
open Finset Mesh
variable {n a b c i j k : ℕ} {L : List ℕ} {B U : Row} {v : ℕ → ℕ}

def pos (L : List ℕ) (x : ℕ) := L.idxOf x

lemma pos_lt (h : i ∈ L) : pos L i<L.length := List.idxOf_lt_length_iff.mpr h

lemma read_pos (h : i ∈ L) : entry L (pos L i)=i := by
  rw [entry_eq (pos_lt h)];exact List.getElem_idxOf (pos_lt h)

lemma pos_entry (w : L.Nodup) (h : i<L.length) : pos L (entry L i)=i := by
  rw [entry_eq h];exact List.idxOf_getElem w i h

structure Intact (n : ℕ) (U : Row) (L : List ℕ) : Prop where
  mem : ∀ x<n, x ∉ U → x ∈ L
  step : ∀ x, x+1<n → x ∉ U → x+1 ∉ U → apart (pos L x) (pos L (x+1))=1

structure Run (L : List ℕ) (B : Row) : Prop where
  solid : Solid B
  mem : ∀ x ∈ B, x ∈ L
  iso : ∀ x ∈ B, ∀ y ∈ B, apart (pos L x) (pos L y)=apart x y

lemma distance_of_step (l : a ≤ b)
    (inj : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, v x=v y → x=y)
    (step : ∀ x, a ≤ x → x<b → apart (v x) (v (x+1))=1) :
    apart (v a) (v b)=apart a b := by
  have aux (c) (u : a ≤ c) (t : c ≤ b) :
      (v c+a=v a+c ∧ ∀ x, a ≤ x → x<c → v x+1=v (x+1)) ∨
      (v c+c=v a+a ∧ ∀ x, a ≤ x → x<c → v (x+1)+1=v x) := by
    induction c, u using Nat.le_induction with
    | base => exact .inl ⟨rfl,by intros;omega⟩
    | succ k hk ih =>
      have s := step k hk t
      unfold apart at s
      rcases hk.eq_or_lt with rfl|h
      · rcases (show v a+1=v (a+1) ∨ v (a+1)+1=v a from by omega) with p|p
        · exact .inl ⟨by omega,by intro x hx hy;rw [show x=a by omega];exact p⟩
        exact .inr ⟨by omega,by intro x hx hy;rw [show x=a by omega];exact p⟩
      have e : v (k-1) ≠ v (k+1) := fun eq => (show k-1 ≠ k+1 by omega)
        (inj _ (mem_Icc.mpr (by omega)) _ (mem_Icc.mpr (by omega)) eq)
      rcases ih (by omega) with ⟨p,q⟩|⟨p,q⟩
      · have r := q (k-1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at r
        refine .inl ⟨by omega,?_⟩
        intro x hx hy
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hy) with y|rfl
        · exact q _ hx y
        omega
      have r := q (k-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at r
      refine .inr ⟨by omega,?_⟩
      intro x hx hy
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hy) with y|rfl
      · exact q _ hx y
      omega
  have := aux b l le_rfl
  unfold apart;omega

lemma Intact.run (w : Intact n U L) (t : Solid B) (s : B ⊆ range n) (u : Disjoint B U) :
    Run L B := by
  have ne (x) (h : x ∈ B) := disjoint_left.mp u h
  have mem (x) (h : x ∈ B) : x ∈ L := w.mem _ (mem_range.mp (s h)) (ne _ h)
  have aux (x) (hx : x ∈ B) (y) (hy : y ∈ B) (l : x ≤ y) :
      apart (pos L x) (pos L y)=apart x y := by
    have b := t _ hx _ hy
    apply distance_of_step l
    · exact fun _ hm _ hk => (List.idxOf_inj (mem _ (b hm)) (mem _ (b hk))).mp
    intro i hi h
    have e : i+1 ∈ B := b (mem_Icc.mpr (by omega))
    exact w.step i (mem_range.mp (s e)) (ne _ (b (mem_Icc.mpr (by omega)))) (ne _ e)
  refine ⟨t,mem,?_⟩
  intro x hx y hy
  rcases le_total x y with p|p
  · exact aux _ hx _ hy p
  have := aux _ hy _ hx p
  unfold apart at *;omega

lemma Run.sign (h : Run L B) : ∃ p, Sign (· ∈ B) id (pos L) p := by
  rcases B.eq_empty_or_nonempty with e|ne
  · exact ⟨true,by simp [Sign,e]⟩
  let a := B.min' ne
  let b := B.max' ne
  have m : a ∈ B := B.min'_mem ne
  have k : b ∈ B := B.max'_mem ne
  have l (x) (hx : x ∈ B) : a ≤ x ∧ x ≤ b := ⟨B.min'_le _ hx,B.le_max' _ hx⟩
  have d := h.iso _ m _ k
  refine ⟨decide (pos L a ≤ pos L b),?_⟩
  intro x hx y hy e
  have := l _ hx
  have := l _ hy
  have := h.iso _ m _ hx
  have := h.iso _ m _ hy
  have := h.iso _ hx _ k
  have := h.iso _ hy _ k
  simp only [id,earlier,decide_eq_true_eq,apart] at *
  split <;> omega

lemma Solid.band (s : Solid B) (x : a ∈ B) (y : b ∈ B) (l : min a b ≤ i) (u : i ≤ max a b) :
    i ∈ B := by
  rcases le_total a b with h|h
  · exact s _ x _ y (mem_Icc.mpr (by omega))
  exact s _ y _ x (mem_Icc.mpr (by omega))

lemma Run.between (h : Run L B) (m : a ∈ B) (k : b ∈ B)
    (l : pos L a ≤ i) (u : i ≤ pos L b) :
    entry L i ∈ B ∧ pos L (entry L i)=i := by
  have d := h.iso _ m _ k
  let x := if a ≤ b then a+(i-pos L a) else a-(i-pos L a)
  unfold apart at d
  have t : x ∈ B := by
    apply h.solid.band m k <;> unfold x <;> split <;> omega
  have p := h.iso _ m _ t
  have q := h.iso _ t _ k
  unfold apart at p q
  have z : pos L x=i := by have z : x = if a ≤ b then a+(i-pos L a) else a-(i-pos L a) := rfl; split at z <;> omega
  have e : entry L i=x := z ▸ read_pos (h.mem _ t)
  rw [e];exact ⟨t,z⟩
end CycleLengths.Shorten
