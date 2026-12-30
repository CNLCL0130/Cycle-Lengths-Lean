import CycleLengths.Light

namespace CycleLengths.Segment
open SimpleGraph Finset Mesh
open scoped Pointwise
variable {V : Type*} {G : SimpleGraph V} {n a b c d h : ℕ} {P : Segment G n}
  {X Y F K : Row} {I : Finset (Slice n)}

def Separated (F : Row) := ∀ x ∈ F, ∀ y ∈ F, x<y → x+3 ≤ y

structure Series (X : Row) (b c : ℕ) : Prop where
  zero : 0 ∈ X
  last : b ∈ X
  record : ∃ F ⊆ X, c ≤ 4*#F ∧ Separated F ∧ ∀ x ∈ F, x+3 ≤ b

lemma Separated.slide (h : Separated F) (a : ℕ) : Separated (Raise.slide a F) := by
  intro x hx y hy lt
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  exact (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (h _ hx' _ hy' (by omega)) _)

lemma Series.add (p : Series X a c) (q : Series Y b d) :
    Series (X+Y) (a+b) (c+d) := by
  obtain ⟨R,s,u,v,w⟩ := p.record
  obtain ⟨T,t,e,f,g⟩ := q.record
  have l (x) (hx : x ∈ Raise.slide a T) := (Raise.slide_iff.mp hx).1
  have dis : Disjoint R (Raise.slide a T) := by
    apply disjoint_left.mpr
    intro x hx h
    have := w x hx
    have := l x h
    omega
  refine ⟨by simpa using add_mem_add p.zero q.zero,add_mem_add p.last q.last,
    R ∪ Raise.slide a T,?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with r|r
    · simpa using add_mem_add (s r) q.zero
    obtain ⟨y,hy,rfl⟩ := mem_image.mp r
    exact add_mem_add p.last (t hy)
  · rw [card_union_of_disjoint dis,Raise.slide_size];omega
  · intro x hx y hy lt
    rcases mem_union.mp hx with x1|x2 <;> rcases mem_union.mp hy with y1|y2
    · exact v _ x1 _ y1 lt
    · exact (w _ x1).trans (l _ y2)
    · have := w _ y1
      have := l _ x2
      omega
    exact f.slide a _ x2 _ y2 lt
  intro x hx
  rcases mem_union.mp hx with u|u
  · exact (w _ u).trans (Nat.le_add_right _ _)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp u
  have := g y hy
  omega

lemma div_gap {x y : ℕ} (big : 2<d) (u : d ∣ x) (v : d ∣ y) (lt : x<y) : x+3 ≤ y := by
  have := Nat.le_of_dvd (by omega : 0<y-x) (Nat.dvd_sub v u)
  omega

lemma heavy (P : Segment G n) (big : 2<P.modulus) (bound : c ≤ covered P.chords) :
    Series P.savings P.longestSaving c := by
  have last : P.longestSaving ∈ P.savings := Dense.top_mem P.zero
  have b := (large_gcd (P:=P) (S:=P.chords) (fun _ hi => valid _ hi) big).2
  refine ⟨P.zero,last,P.savings.erase P.longestSaving,erase_subset _ _,
    by rw [card_erase_of_mem last];omega,?_,?_⟩
  · intro x hx y hy lt
    exact div_gap big (dvd (mem_erase.mp hx).2) (dvd (mem_erase.mp hy).2) lt
  intro x hx
  obtain ⟨ne,m⟩ := mem_erase.mp hx
  exact div_gap big (dvd m) (dvd last) (lt_of_le_of_ne (le_max m) ne)

lemma Singles.heavy (s : P.Singles I K h) (big : ∀ i ∈ I, 2<P.localGcd i) :
    Series (∑ i ∈ I, P.localSet i) (∑ i ∈ I, Dense.top (P.localSet i)) (∑ i ∈ I, Slice.count K i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨by simp,by simp,∅,empty_subset _,by simp,by simp [Separated],by simp⟩
  | @insert i I out ih =>
    rw [sum_insert out,sum_insert out,sum_insert out]
    have hi := mem_insert_self i I
    exact (Segment.heavy _ (big i hi) (s.count i hi)).add
      (ih (s.sub (subset_insert _ _)) (fun _ hj => big _ (mem_insert_of_mem hj)))
end CycleLengths.Segment
