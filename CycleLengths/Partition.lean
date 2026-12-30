import CycleLengths.Reflect
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh Paired
variable {V : Type*} {G : SimpleGraph V} {n h m l j g b : ℕ} {P Q : Segment G n}
  {I : Finset (Slice n)} {K : Row}

lemma Singles.opposite (s : P.Singles I K h) (o : P.Opposite Q) (sub : K ⊆ range (n+1)) :
    Q.Singles (I.image Slice.mirror) (reflect n K) h := by
  constructor
  · intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := s.sep i hi j hj (fun eq => ne (congrArg _ eq))
    have := i.order
    have := j.order
    have := i.bound
    have := j.bound
    simp only [Slice.mirror];omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [Slice.mirror_size];exact s.size i hi
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [Slice.mirror_count i sub]
  exact (s.count i hi).trans (o.local_cover i)

/-- The geometry of the partition. K can be any counted set covered by its
single intervals and pairs. j, l and g bound the counts of singles, pairs and groups. -/
def Partition (P : Segment G n) (K : Row) (h j l g : ℕ) :=
  K ⊆ range (n+1) ∧ ∃ (I : Finset (Slice n)) (Y : Slice n) (m : ℕ),
    #I=j ∧ P.Singles I K h ∧ P.Layout K h Y I m l g ∧ #K ≤ (∑ i ∈ I, Slice.count K i)+m

def Ready (P : Segment G n) (K : Row) (h j l g : ℕ) :=
  ∃ (I : Finset (Slice n)) (m : ℕ), #I=j ∧ P.Singles I K h ∧ #K ≤ (∑ i ∈ I, Slice.count K i)+m ∧
    ∀ (f : Slice n → ℕ), P.Prepared I f → ∀ b, 0<b → 0<h →
    Account P.savings (∑ x ∈ I, f x) n h m (pairError l g b h)

lemma Partition.ready (p : P.Partition K h j l g) : P.Ready K h j l g := by
  obtain ⟨_,I,Y,m,c,s,u,t⟩ := p
  exact ⟨I,m,c,s,t,fun _ w _ => u.process w⟩

lemma Ready.opposite (p : P.Ready K h j l g) (o : P.Opposite Q) (sub : K ⊆ range (n+1)) :
    Q.Ready (reflect n K) h j l g := by
  obtain ⟨I,m,c,s,t,r⟩ := p
  refine ⟨I.image Slice.mirror,m,?_,s.opposite o sub,?_,?_⟩
  · rwa [card_image_of_injective _ Slice.mirror_inj]
  · rw [reflect_card sub,sum_image Slice.mirror_inj.injOn,
      sum_congr rfl (fun x _ => x.mirror_count sub)]
    exact t
  intro f w b bp hp
  rw [← o.savings_eq,sum_image Slice.mirror_inj.injOn]
  apply r _ _ b bp hp
  refine ⟨s.sep,?_⟩
  intro i hi
  have v := o.symm.save (w.save _ (mem_image_of_mem _ hi)) i.mirror.bound
  change P.Saving i.mirror.mirror.lo i.mirror.mirror.hi _ at v
  rwa [Slice.twice] at v

lemma Partition.reflected (p : P.Partition K h j l g) :
    P.flip.Ready (reflect n K) h j l g := p.ready.opposite P.opposite_flip p.1
end CycleLengths.Segment
