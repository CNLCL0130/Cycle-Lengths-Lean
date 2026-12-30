import CycleLengths.Symbols
namespace CycleLengths.Shorten
open Finset Mesh
variable {T I C : Row} {n x y a b m : ℕ} {f : ℕ → ℕ}

def width (T : Row) (f : ℕ → ℕ) (I : Row) := #I+#(heads T f I)

lemma exact_width (T : Row) (f : ℕ → ℕ) (l : a ≤ b) :
    location T f b=location T f a+width T f (Ico a b) := by
  let U := T.filter (fun x => f x<a)
  let V := T.filter (fun x => f x<b)
  have s : U ⊆ V := fun i hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le l⟩
  have eq : heads T f (Ico a b)=V \ U := by
    ext i
    simp only [heads,U,V,mem_filter,mem_Ico,mem_sdiff]
    by_cases hi : i ∈ T <;> simp [hi];omega
  have v := card_sdiff_add_card_eq_card s
  rw [width,eq,Nat.card_Ico]
  change b+#V=a+#U+(b-a+#(V \ U))
  omega

lemma head_cross (h : x ∈ T) (f : ℕ → ℕ) :
    location T f a ≤ onHead T f x ↔ a ≤ f x := by
  have z := head_pos (f:=f) h
  constructor
  · intro g
    exact le_of_not_gt fun lt => not_le.mpr z.2 (((loc_mono _ _).monotone lt).trans g)
  exact fun le => ((loc_mono _ _).monotone le).trans z.1.le

lemma token_inside (h : x ∈ T) (f : ℕ → ℕ) :
    onHead T f x ∈ Ico (location T f a) (location T f b) ↔ f x ∈ Ico a b := by
  rw [mem_Ico,mem_Ico,← not_le,head_cross h,head_cross h,not_le]

lemma width_budget (T : Row) (f : ℕ → ℕ) (I : Row)
    (cap : ∀ i, #(heads T f {i}) ≤ m) : width T f I ≤ #I*(m+1) := by
  have e : heads T f I=I.biUnion (fun i => heads T f {i}) := by
    ext x
    simp only [heads,mem_filter,mem_biUnion,mem_singleton]
    exact ⟨fun h => ⟨_,h.2,h.1,rfl⟩,by rintro ⟨i,hi,hx,rfl⟩;exact ⟨hx,hi⟩⟩
  rw [width,e,Nat.mul_succ,Nat.add_comm]
  exact Nat.add_le_add_right (card_biUnion_le_card_mul _ _ _ (fun i _ => cap i)) _

def splitAtPos (n : ℕ) (T : Row) (f : ℕ → ℕ) (i : ℕ) :=
  (range n).filter fun x => location T f x < i ∧ i<location T f (x+1)

def splitSet (n : ℕ) (T : Row) (f : ℕ → ℕ) (C : Row) := C.biUnion (splitAtPos n T f)

lemma one_split (n T f i) : #(splitAtPos n T f i) ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  have v := (mem_filter.mp hx).2
  have w := (mem_filter.mp hy).2
  rcases lt_trichotomy x y with l|l|l
  · exact False.elim (not_le.mpr v.2 (((loc_mono _ _).monotone l).trans w.1.le))
  · exact l
  exact False.elim (not_le.mpr w.2 (((loc_mono _ _).monotone l).trans v.1.le))

theorem rounding (n T f C) (cap : ∀ i, #(heads T f {i}) ≤ m) :
    let U := splitSet n T f C
    #((T ∩ U) ∪ heads T f U) ≤ #C*(m+1) := by
  intro U
  have size : #U ≤ #C := by
    simpa using card_biUnion_le_card_mul C (splitAtPos n T f) 1 (fun _ _ => one_split _ _ _ _)
  exact (arrow_budget T f U).trans
    ((width_budget T f U cap).trans (Nat.mul_le_mul_right _ size))

theorem no_split (ar : Arrows n T f) (h : x ∈ T) (ok : f x ∉ splitSet n T f C)
    (p : a ∈ C) :
    location T f (f x)<a ↔ onHead T f x<a := by
  refine ⟨?_,fun t => (head_pos h).1.trans t⟩
  intro l
  by_contra! g
  exact ok (mem_biUnion.mpr ⟨a,p,mem_filter.mpr ⟨mem_range.mpr (ar.fit _ h),l,
    g.trans_lt (head_pos h).2⟩⟩)
end CycleLengths.Shorten
