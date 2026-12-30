import CycleLengths.Suffix
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh Raise
open scoped Pointwise
variable {V : Type*} {G : SimpleGraph V} {n y j q l t Q o s M N : ℕ} {P : Segment G n}
  {I J : Row} {E : ℕ → Row} {β : ℚ} {z : ℕ → ℕ}

lemma Suffix.save_at (a : P.Suffix I y j q) {x : ℕ}
    (xy : x<y) (pre : P.Saving 0 x s) (edge : G.Adj (P.v x) (P.v j))
    (len : o+x+q+1=n+s) : o ∈ P.savings := by
  obtain ⟨k,g,p⟩ := pre
  exact (p.link edge a.path (by intro i h u;omega)).save (by omega)

theorem Suffix.attainable [NeZero M] (a : P.Suffix I y j q)
    (cell : J=Ico l (l+N)) (hy : y=l+N-t) (wide : 2*t ≤ N)
    (later : ∀ i ∈ I, l+N ≤ i ∧ i ≤ n)
    (edge : ∀ i ∈ I, ∀ p ∈ J ∩ E i, G.Adj (P.v p) (P.v i))
    (pre : P.Saving 0 l s) (origin : o+y+q=n+s) (slots : Slots (I.erase j) z l t Q) :
    slide o (Raise.attainable M β J (E j) (N-2*t) Q y (I.erase j) z E) ⊆ P.savings := by
  intro r hr
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
  obtain ⟨w,hw,v,hv,rfl⟩ := mem_add.mp hu
  obtain ⟨hw,wp⟩ := mem_filter.mp hw
  rw [mem_range] at hw
  let p := y-1-w
  have l0 : l+t ≤ p := by unfold p;omega
  have p0 : p<y := by unfold p;omega
  have el : p ∈ J := by rw [cell,mem_Ico];omega
  have yn := a.start.trans a.last
  have h (i) (hi : i ∈ I.erase j) := later i (mem_erase.mp hi).2
  have d (i) (hi : i ∈ I.erase j) : p < i ∧ i ≤ n := by
    have := h i hi
    omega
  have l' (i) (hi : i ∈ I.erase j) : l ≤ z i-1-Q := by have := slots.left i hi;omega
  have u' (i) (hi : i ∈ I.erase j) : z i+Q-1 ≤ p := by have := slots.right i hi;omega
  obtain ⟨k,hk,det⟩ := detours (P:=P) (a:=l) (b:=p) (by omega) (by omega) d slots l' u'
    (fun i hi _ h => jump_choices slots cell (by omega) hi (edge _ (mem_erase.mp hi).2) h) hv
  obtain ⟨m,hm,before⟩ := pre
  have toLeaf := before.join det (by
    intro x hx hx'
    rcases hx' with h'|h'
    · omega
    have := d _ h'
    omega)
  have final := toLeaf.link (edge j a.mem _ (mem_inter.mpr ⟨el,wp⟩)) a.path (by
    intro x hx hy'
    rcases hx with h'|h'|h'
    · omega
    · omega
    obtain ⟨e,g⟩ := mem_erase.mp h'
    exact e (hy'.2 g))
  exact final.save (by unfold p at hk;omega)
end CycleLengths.Segment
