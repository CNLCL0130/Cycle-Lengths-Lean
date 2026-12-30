import CycleLengths.LevelCount
namespace CycleLengths.Example
open Finset SimpleGraph
variable {n a b i j k l x y z m s r p u : ℕ} {f h : ℕ → ℕ} {R : ℕ → ℕ → Prop}
  {G : SimpleGraph (Fin (n+1))} {C : RingOrder G l}

variable {D A B : Finset ℕ}

/-- Copy with local vertices 0,...,5. The local edges have differences 1
and 3, so these are all even-odd edges except 05. The last vertex may
be identified with the start of the next copy. -/
def cellEdge (D : Finset ℕ) (x y : ℕ) :=
  x+1=y ∨ (x+3=y ∧ ∃ a ∈ D, a ≤ x ∧ x ≤ a+2)

structure Cells (D : Finset ℕ) (n : ℕ) : Prop where
  zero : 0 ∈ D
  fit : ∀ a ∈ D, a+5 ≤ n
  sep : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → a+5 ≤ b ∨ b+5 ≤ a
  full : ∀ i ≤ n, ∃ a ∈ D, a ≤ i ∧ i ≤ a+5

lemma Cells.back (v : Cells D n) : Backbone n (cellEdge D) :=
  ⟨by have := v.fit _ v.zero;omega,fun _ _ => .inl rfl⟩

lemma cell_edges (a : x ∈ D) (u : x ≤ i) (w : i<j) (b : j ≤ x+5) :
    cellEdge D i j ↔ (i%2 ≠ j%2 ∧ ¬(i=x ∧ j=x+5)) := by
  constructor
  · rintro (l|⟨l,_⟩) <;> omega
  intro h
  rcases (show i+1=j ∨ i+3=j by omega) with p|p
  · exact .inl p
  exact .inr ⟨p,x,a,u,by omega⟩

lemma Cells.ends (v : Cells D n) (h : a ∈ D) :
    Wall (cellEdge D) a ∧ Wall (cellEdge D) (a+5) := by
  constructor <;> intro x y e <;> rcases e with p|⟨p,i,u,w,z⟩
  · omega
  · by_cases l : a=i
    · omega
    have := v.sep _ h _ u l;omega
  · omega
  by_cases l : a=i
  · omega
  have := v.sep _ h _ u l;omega

lemma Cells.bound (v : Cells D n) : BoundedBlocks n 6 (cellEdge D) := by
  intro x y h b
  obtain ⟨i,u,w,z⟩ := v.full (x+1) (by omega)
  by_cases l : x< i
  · exact ⟨i,l,by omega,(v.ends u).1⟩
  exact ⟨i+5,by omega,by omega,(v.ends u).2⟩

def before (D : Finset ℕ) (i : ℕ) := D.filter fun x => x+3 ≤ i
def level (D : Finset ℕ) (i : ℕ) := i-2*#(before D i)

lemma Cells.room (v : Cells D n) (i : ℕ) : 2*#(before D i) ≤ i := by
  have b : #(before D i) ≤ #(range (i/2)) := by
    apply card_le_card_of_injOn (fun x => x/2)
    · intro x h
      have := (mem_filter.mp h).2
      exact mem_range.mpr (by omega)
    intro x h y m e
    by_contra ne
    have := v.sep x (mem_filter.mp h).1 y (mem_filter.mp m).1 ne
    dsimp at e;omega
  rw [card_range] at b;omega

lemma Cells.width (v : Cells D n) (u : i ≤ j) (r : j ≤ i+3) :
    #(before D i) ≤ #(before D j) ∧ #(before D j) ≤ #(before D i)+1 := by
  have sub : before D i ⊆ before D j := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans u⟩
  have a : #(before D j \ before D i) ≤ 1 := by
    apply card_le_one.mpr
    intro x h y m
    obtain ⟨b,c⟩ := mem_sdiff.mp h
    obtain ⟨d,e⟩ := mem_sdiff.mp m
    simp only [before,mem_filter] at b c d e
    by_contra ne
    have := v.sep _ b.1 _ d.1 ne
    have : ¬ x+3 ≤ i := fun q => c ⟨b.1,q⟩
    have : ¬ y+3 ≤ i := fun q => e ⟨d.1,q⟩
    omega
  exact ⟨card_le_card sub,by have := card_sdiff_add_card_eq_card sub;omega⟩

lemma Cells.grade (v : Cells D n) : Grade n (cellEdge D) (level D) := by
  intro i j _ _ e
  have := v.room i
  have := v.room j
  unfold level
  rcases e with rfl|⟨rfl,a,h,b,c⟩
  · have := v.width (show i ≤ i+1 by omega) (by omega);omega
  have := v.width (show i ≤ i+3 by omega) (by omega)
  have s : before D i ⊂ before D (i+3) := by
    refine ⟨fun x m => mem_filter.mpr ⟨(mem_filter.mp m).1,by have := (mem_filter.mp m).2;omega⟩,?_⟩
    intro u
    have := (mem_filter.mp (u (mem_filter.mpr ⟨h,by omega⟩))).2;omega
  have := card_lt_card s
  omega

lemma Cells.top (v : Cells D n) : level D n+2*#D=n := by
  have e : before D n=D := filter_true_of_mem fun x h => by have := v.fit x h;omega
  have b := v.room n
  rw [level,e];rw [e] at b;omega
end CycleLengths.Example
