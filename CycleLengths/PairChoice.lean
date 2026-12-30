import CycleLengths.Progression
namespace CycleLengths.Paired
open Finset Mesh
open scoped Pointwise
variable {ι : Type*} {I C : Finset ι} {J : ι → Row} {f p : ι → ℕ}
  {h g d : ℕ}

lemma Flexible.extend [DecidableEq ι] (r : Flexible C J p h d) (sub : C ⊆ I)
    (eq : ∀ i ∈ C, f i=p i) (ok : ∀ i ∈ I, f i ∈ J i) : Flexible I J f h d := by
  intro x hx t ht e
  obtain ⟨y,hy,w⟩ := r x hx t ht e
  have m : (∑ i ∈ I \ C, f i) ∈ ∑ i ∈ I \ C, J i :=
    Segment.sum_iff.mpr ⟨f,fun _ hi => ok _ (sdiff_subset hi),rfl⟩
  rw [← sum_sdiff sub,← sum_sdiff sub (f:=f),sum_congr (s₁:=C) rfl eq]
  exact ⟨_,add_mem_add m hy,by rw [Nat.add_assoc,w,Nat.add_assoc]⟩

variable [LinearOrder ι]

def prev (I : Finset ι) (i : ι) := I.filter (· < i)

lemma one_class (gp : 0<g) (dp : 0<d) (z : ∀ i ∈ I, 0 ∈ J i) :
    ∃ C ⊆ I, #C ≤ quota g ∧ (∀ i ∈ C, (J i).gcd id=d) ∧
    ∃ p, (∀ i ∈ C, p i ∈ J i) ∧
      ∀ i ∈ I, Wide g h d (J i) → i ∉ C → C ⊆ prev I i ∧ Flexible C J p h d := by
  classical
  let D := I.filter (fun i => Wide g h d (J i))
  obtain ⟨C,s,sz,out⟩ := first D (quota g)
  have sub := s.trans (filter_subset _ _)
  have r : ∀ j ∈ C, Wide g h d (J j) := fun j hj => (mem_filter.mp (s hj)).2
  refine ⟨C,sub,sz,fun i hi => (r _ hi).rich.2.1,?_⟩
  by_cases ex : ∃ i ∈ D, i ∉ C
  · obtain ⟨j,hj,u⟩ := ex
    obtain ⟨p,hp,v⟩ := middle gp dp (mem_filter.mp hj).2.small r (out j hj u).1
    exact ⟨p,hp,fun i hi w e =>
      ⟨fun j hj => mem_filter.mpr ⟨sub hj,(out i (mem_filter.mpr ⟨hi,w⟩) e).2 j hj⟩,v⟩⟩
  exact ⟨fun _ => 0,fun i hi => z i (sub hi),fun i hi w e =>
    False.elim (ex ⟨i,mem_filter.mpr ⟨hi,w⟩,e⟩)⟩

structure Choice (I : Finset ι) (J : ι → Row) (g h : ℕ) (E : Finset ι) (f : ι → ℕ) : Prop where
  sub : E ⊆ I
  card : #E ≤ g*quota g
  ok : ∀ i ∈ I, f i ∈ J i
  off : ∀ i ∈ I \ E, f i=0
  flex : ∀ i ∈ I \ E, ∀ d, Wide g h d (J i) → Flexible (prev I i) J f h d

theorem choose (gp : 0<g) (z : ∀ i ∈ I, 0 ∈ J i) (h : ℕ) :
    ∃ E f, Choice I J g h E f := by
  classical
  have setup (d : ℕ) := one_class (h:=h) gp (Nat.succ_pos d) z
  choose C sub size key p ok flex using setup
  let E := (range g).biUnion C
  let f := fun i => if i ∈ E then p ((J i).gcd id-1) i else 0
  have eq (d : ℕ) (hd : d<g) (i : ι) (hi : i ∈ C d) : f i=p d i := by
    have e : i ∈ E := mem_biUnion.mpr ⟨d,mem_range.mpr hd,hi⟩
    simp [f,e,key d i hi]
  have hf (i) (hi : i ∈ I) : f i ∈ J i := by
    by_cases e : i ∈ E
    · obtain ⟨d,hd,u⟩ := mem_biUnion.mp e
      rw [eq d (mem_range.mp hd) i u];exact ok d i u
    simpa [f,e] using z i hi
  refine ⟨E,f,fun i hi => ?_,?_,hf,?_,?_⟩
  · obtain ⟨d,_,e⟩ := mem_biUnion.mp hi
    exact sub d e
  · apply card_biUnion_le.trans
    simpa using (sum_le_sum (s:=range g) (f:=fun d => #(C d)) (g:=fun _ => quota g)
      fun i _ => size i)
  · intro i hi
    simp [f,(mem_sdiff.mp hi).2]
  intro i hi d r
  obtain ⟨u,v⟩ := mem_sdiff.mp hi
  have dp := r.pos
  have dg := r.bound
  have l : d-1 < g := by omega
  have out : i ∉ C (d-1) := fun e => v (mem_biUnion.mpr ⟨_,mem_range.mpr l,e⟩)
  obtain ⟨s,b⟩ := flex (d-1) i u (by rwa [show (d-1).succ = d by omega]) out
  rw [show (d-1).succ = d by omega] at b
  exact b.extend s (eq _ l) fun j hj => hf j (mem_filter.mp hj).1
end CycleLengths.Paired
