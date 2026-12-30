import CycleLengths.EvenSums

namespace CycleLengths.EvenSums
open Finset Budget Dense
open scoped Pointwise
variable {ι : Type*} {I : Finset ι} {U : ι → Row} {w : ι → ℕ} {g h d : ℕ}

structure Mixed (I : Finset ι) (U : ι → Row) (w : ι → ℕ) (g h : ℕ) : Prop where
  gp : 0<g
  rich : ∀ i ∈ I, Rich g h 1 (U i) ∨ Rich g h 2 (U i)
  cap : ∀ i ∈ I, w i ≤ top (U i)

lemma Mixed.sub {A} (p : Mixed I U w g h) (s : A ⊆ I) : Mixed A U w g h :=
  ⟨p.gp,fun _ hi => p.rich _ (s hi),fun _ hi => p.cap _ (s hi)⟩

lemma broad_sum (gp : 0<g) (dp : 0<d) (rich : ∀ i ∈ I, Rich g h d (U i))
    (cap : ∀ i ∈ I, w i ≤ top (U i)) :
    Broad (∑ i ∈ I, U i) d (∑ i ∈ I, w i) (margin g*h) :=
  ⟨sum_zero (fun _ hi => (rich _ hi).1),
    fun _ dv l u => interval_sum gp dp rich dv l (u.trans (sum_le_sum cap))⟩

def firstGroup (I : Finset ι) (U : ι → Row) := I.filter fun i => (U i).gcd id = 1

lemma Mixed.parts [DecidableEq ι] (p : Mixed I U w g h) :
    let J := firstGroup I U
    Broad (∑ i ∈ J, U i) 1 (∑ i ∈ J, w i) (margin g*h) ∧
    Broad (∑ i ∈ I \ J, U i) 2 (∑ i ∈ I \ J, w i) (margin g*h) := by
  intro J
  have s : J ⊆ I := filter_subset _ _
  constructor
  · apply broad_sum p.gp (by decide) _ (p.sub s).cap
    intro i hi
    rcases p.rich _ (s hi) with u|v
    · exact u
    have c : (U i).gcd id = 1 := (mem_filter.mp hi).2
    have := v.2.1
    omega
  apply broad_sum p.gp (by decide) _ (p.sub sdiff_subset).cap
  intro i hi
  obtain ⟨hx,hy⟩ := mem_sdiff.mp hi
  exact (p.rich _ hx).resolve_left (fun u => hy (mem_filter.mpr ⟨hx,u.2.1⟩))

def waste (g h : ℕ) := 8*(margin g*h)+8

lemma Mixed.all (p : Mixed I U w g h) :
    (∃ E : Row, #E ≤ waste g h ∧
      ∀ r ≤ ∑ i ∈ I, w i, r%2=0 → r ∉ E → r ∈ ∑ i ∈ I, U i) ∧
    (∃ r ∈ ∑ i ∈ I, U i, r ≤ ∑ i ∈ I, w i ∧ (∑ i ∈ I, w i) ≤ r+waste g h) ∧
    (∑ i ∈ I, w i)+(∑ i ∈ firstGroup I U, w i) ≤
      2*#(upto (∑ i ∈ I, w i) (∑ i ∈ I, U i))+waste g h := by
  classical
  let J := firstGroup I U
  have s : J ⊆ I := filter_subset _ _
  obtain ⟨a,b⟩ := p.parts
  obtain ⟨E,sz,hits⟩ := a.fill b
  obtain ⟨x,hx,_,x1,x2⟩ := a.near (one_dvd _)
  obtain ⟨y,hy,_,y1,y2⟩ := b.near (dvd_refl _)
  have m := a.count b
  unfold J at s
  rw [← ((add_comm _ _).trans (sum_sdiff s (f:=w))),← ((add_comm _ _).trans (sum_sdiff s (f:=U)))]
  unfold waste
  exact ⟨⟨E,by omega,hits⟩,⟨x+y,add_mem_add hx hy,by omega,by omega⟩,by omega⟩
end CycleLengths.EvenSums
