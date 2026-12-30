import CycleLengths.IntervalSum
import CycleLengths.Budget

namespace CycleLengths.EvenSums
open Finset Budget
open scoped Pointwise
variable {d T a b : ℕ} {X Y : Row}

structure Broad (X : Row) (d a T : ℕ) : Prop where
  zero : 0 ∈ X
  inside : ∀ s, d ∣ s → T ≤ s → s+T ≤ a → s ∈ X

def gaps (a T : ℕ) := Ico 0 T ∪ Ico (a-T) (a+1)

lemma gaps_size (a T : ℕ) : #(gaps a T) ≤ 2*T+1 := by
  apply (card_union_le _ _).trans
  rw [Nat.card_Ico,Nat.card_Ico]
  omega

lemma Broad.hit (p : Broad X d a T) {s : ℕ} (le : s ≤ a) (v : d ∣ s)
    (ok : s ∉ gaps a T) : s ∈ X := by
  simp only [gaps,mem_union,mem_Ico] at ok
  exact p.inside _ v (by omega) (by omega)

lemma Broad.near (p : Broad X d a T) (dv : d ∣ 2) :
    ∃ r ∈ X, r%2=0 ∧ r ≤ a ∧ a ≤ r+2*T+2 := by
  by_cases e : a ≤ 2*T+2
  · exact ⟨0,p.zero,rfl,by omega,by omega⟩
  exact ⟨2*((a-T)/2),p.inside _ (dvd_mul_of_dvd_left dv _) (by omega) (by omega),
    by omega,by omega,by omega⟩

lemma Broad.fill (p : Broad X 1 a T) (q : Broad Y 2 b T) :
    ∃ E : Row, #E ≤ 6*T+4 ∧ ∀ r ≤ a+b, r%2=0 → r ∉ E → r ∈ X+Y := by
  obtain ⟨x,hx,par,l,u⟩ := p.near (one_dvd _)
  let E := gaps a T ∪ (gaps b T).image (x+·) ∪ Ico (x+b+1) (a+b+1)
  refine ⟨E,?_,?_⟩
  · have c : #((gaps b T).image (x+·)) ≤ 2*T+1 := card_image_le.trans (gaps_size _ _)
    have t := card_union_le (gaps a T) ((gaps b T).image (x+·))
    apply (card_union_le _ _).trans
    have := gaps_size a T
    rw [Nat.card_Ico]
    omega
  intro r le even ok
  have h : r ∉ gaps a T ∪ (gaps b T).image (x+·) := fun g => ok (mem_union_left _ g)
  by_cases small : r ≤ a
  · have t := p.hit small (one_dvd _) (fun g => h (mem_union_left _ g))
    simpa using add_mem_add t q.zero
  have v : r ∉ Ico (x+b+1) (a+b+1) := fun g => ok (mem_union_right _ g)
  rw [mem_Ico] at v
  have m := q.hit (s:=r-x) (by omega) (by omega) (fun g =>
    h (mem_union_right _ (mem_image.mpr ⟨_,g,by omega⟩)))
  exact mem_add.mpr ⟨_,hx,_,m,by omega⟩

def upto (a : ℕ) (X : Row) := Icc 0 a ∩ X

lemma Broad.all_count (p : Broad X 1 a T) : a ≤ #(upto a X)+2*T+1 := by
  have sub : Ico 0 a ⊆ upto a X ∪ gaps a T := by
    intro x hx
    have u := mem_Ico.mp hx
    by_cases g : x ∈ gaps a T
    · exact mem_union_right _ g
    exact mem_union_left _ (mem_inter.mpr ⟨mem_Icc.mpr (by omega),p.hit u.2.le (one_dvd _) g⟩)
  have l := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at l
  have := gaps_size a T
  omega

lemma Broad.even_count (p : Broad X 2 a T) : a ≤ 2*#(upto a X)+4*T+4 := by
  have sub : part (Ico 0 a) 0 ⊆ upto a X ∪ gaps a T := by
    intro x hx
    obtain ⟨hx,u⟩ := mem_filter.mp hx
    have l := mem_Ico.mp hx
    by_cases g : x ∈ gaps a T
    · exact mem_union_right _ g
    exact mem_union_left _ (mem_inter.mpr ⟨mem_Icc.mpr (by omega),p.hit l.2.le (by omega) g⟩)
  have l := (card_le_card sub).trans (card_union_le _ _)
  have v := parity_size 0 a (by decide : 0<2)
  rw [Nat.card_Ico] at v
  have := gaps_size a T
  omega
theorem sum_lower {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B - 1 ≤ #(A+B) := by
  let a := A.max' hA
  let b := B.min' hB
  have ha : a ∈ A := max'_mem _ _
  have hb : b ∈ B := min'_mem _ _
  have inter : (A+{b}) ∩ ({a}+B) = {a+b} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_inter.mpr ⟨add_mem_add ha (mem_singleton_self _),
      add_mem_add (mem_singleton_self _) hb⟩, ?_⟩
    intro z hz
    obtain ⟨x,hx,t,ht,he⟩ := mem_add.mp (mem_inter.mp hz).1
    obtain ⟨s,hs,y,hy,hf⟩ := mem_add.mp (mem_inter.mp hz).2
    have xa : x ≤ a := le_max' _ _ hx
    have by' : b ≤ y := min'_le _ _ hy
    rw [mem_singleton.mp ht] at he
    rw [mem_singleton.mp hs] at hf
    omega
  have h := card_union_add_card_inter (A+{b}) ({a}+B)
  rw [inter,card_singleton,card_add_singleton,card_singleton_add] at h
  have e := card_le_card (show (A+{b}) ∪ ({a}+B) ⊆ A+B from union_subset
    (add_subset_add (Subset.refl _) (singleton_subset_iff.mpr hb))
    (add_subset_add (singleton_subset_iff.mpr ha) (Subset.refl _)))
  omega

lemma Broad.count (p : Broad X 1 a T) (q : Broad Y 2 b T) :
    2*a+b ≤ 2*#(upto (a+b) (X+Y))+8*T+8 := by
  have sub : upto a X + upto b Y ⊆ upto (a+b) (X+Y) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨l,u⟩ := mem_inter.mp hx
    obtain ⟨r,v⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.add_le_add (mem_Icc.mp l).2 (mem_Icc.mp r).2⟩,
      add_mem_add u v⟩
  have v := (sum_lower (A:=upto a X) (B:=upto b Y)
    ⟨0,mem_inter.mpr ⟨mem_Icc.mpr (by omega),p.zero⟩⟩
    ⟨0,mem_inter.mpr ⟨mem_Icc.mpr (by omega),q.zero⟩⟩).trans (card_le_card sub)
  have := p.all_count
  have := q.even_count
  omega
end CycleLengths.EvenSums
