import CycleLengths.Retained
namespace CycleLengths.Raise
open Finset Mesh
variable {Q M z L : ℕ} {J H X : Row} {β : ℚ} {f : ℕ → ℕ} {φ : ZMod M → ZMod M}

def pull (Q : ℕ) (f : ℕ → ℕ) (X : Row) := (range Q).filter fun i => f i ∈ X

structure Chart (Q : ℕ) (H : Row) (f : ℕ → ℕ) (φ : ZMod M → ZMod M) : Prop where
  sub : ∀ i < Q, f i ∈ H
  inj : Set.InjOn f ↑(range Q)
  int : ∀ J ⊆ range Q, Interval J → Interval (J.image f)
  cast : ∀ i < Q, (f i:ZMod M) = φ i
  faithful : Function.Injective φ

lemma right_chart (M : ℕ) (bd : Ico z (z+Q) ⊆ H) :
    Chart Q H (fun i => z+i) (fun r : ZMod M => z+r) := by
  refine ⟨fun i hi => bd (mem_Ico.mpr (by omega)),fun _ _ _ _ h => Nat.add_left_cancel h,
    ?_,fun i _ => Nat.cast_add z i,fun _ _ h => add_left_cancel h⟩
  rintro J _ ⟨a,b,rfl⟩
  refine ⟨z+a,z+b,?_⟩
  ext x
  simp only [mem_image,mem_Ico]
  constructor
  · rintro ⟨y,⟨l,u⟩,rfl⟩
    omega
  exact fun h => ⟨x-z,by omega⟩

lemma left_chart (M : ℕ) (le : Q ≤ z+1) (bd : Ico (z+1-Q) (z+1) ⊆ H) :
    Chart Q H (fun i => z-i) (fun r : ZMod M => z-r) := by
  refine ⟨fun i hi => bd (mem_Ico.mpr (by omega)),?_,?_,fun i hi => Nat.cast_sub (by omega),
    fun _ _ h => sub_right_inj.mp h⟩
  · intro i hi j hj e
    have := mem_range.mp hi
    have := mem_range.mp hj
    dsimp at e
    omega
  rintro J sub ⟨a,b,rfl⟩
  refine ⟨z+1-b,z+1-a,?_⟩
  ext x
  simp only [mem_image,mem_Ico]
  constructor
  · rintro ⟨y,⟨l,u⟩,rfl⟩
    have := mem_range.mp (sub (mem_Ico.mpr ⟨l,u⟩))
    omega
  exact fun h => ⟨z-x,by omega⟩

lemma Chart.card (c : Chart Q H f φ) (sub : J ⊆ range Q) : #(J.image f) = #J :=
  card_image_of_injOn (c.inj.mono sub)

lemma Chart.inside (c : Chart Q H f φ) (sub : J ⊆ range Q) : J.image f ⊆ H :=
  image_subset_iff.mpr (fun x hx => c.sub x (mem_range.mp (sub hx)))

lemma Chart.mean (c : Chart Q H f φ) (sub : J ⊆ range Q) (X : Row) :
    Mesh.mean (pull Q f X) J = Mesh.mean X (J.image f) := by
  have eq : (J ∩ pull Q f X).image f = J.image f ∩ X := by
    ext x
    simp only [pull,mem_inter,mem_image,mem_filter]
    constructor
    · rintro ⟨i,⟨h,_,u⟩,rfl⟩
      exact ⟨⟨_,h,rfl⟩,u⟩
    rintro ⟨⟨i,h,rfl⟩,u⟩
    exact ⟨_,⟨h,sub h,u⟩,rfl⟩
  rw [mean_eq,mean_eq,← eq,c.card sub,c.card (inter_subset_left.trans sub)]

lemma Chart.density (c : Chart Q H f φ) (r : Regular X H β L)
    (sub : J ⊆ range Q) (int : Interval J) (big : #H ≤ L * #J) :
    Mesh.mean X H-β ≤ Mesh.mean (pull Q f X) J := by
  have l := (abs_le.mp (r _ (c.inside sub) (c.int J sub int) (by rwa [c.card sub]))).1
  rw [c.mean sub]
  linarith

lemma Chart.lift (c : Chart Q H f φ) {r : ZMod M} (sub : J ⊆ range Q)
    (hr : r ∈ residues M (J.image f ∩ X)) :
    ∃ x ∈ J ∩ pull Q f X, φ x = r := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
  obtain ⟨h,e⟩ := mem_inter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact ⟨_,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨sub hx,e⟩⟩,(c.cast x (mem_range.mp (sub hx))).symm⟩

lemma Chart.support (c : Chart Q H f φ) {R : Finset (ZMod M)} {x : ℕ}
    (hx : x ∈ pull Q f (keep R X)) : φ x ∈ R := by
  obtain ⟨hq,h⟩ := mem_filter.mp hx
  rw [← c.cast _ (mem_range.mp hq)]
  exact (mem_filter.mp h).2
end CycleLengths.Raise
