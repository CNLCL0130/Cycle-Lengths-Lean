import CycleLengths.StarSum
namespace CycleLengths.Raise
open Mesh Finset
variable {o : ℤ} {S : Set ℤ} {H X : Row} {P : Finset Row} {n : ℕ}

def translateZ (o : ℤ) (H : Row) := H.image fun i : ℕ => o+(i:ℤ)
lemma translated_iff {x : ℤ} : x ∈ translateZ o H ↔ o ≤ x ∧ (x-o).toNat ∈ H := by
  rw [translateZ,mem_image]
  constructor
  · rintro ⟨i,m,rfl⟩
    exact ⟨by omega,by simpa using m⟩
  exact fun h => ⟨_,h.2,by omega⟩

lemma translateZ_inj (o : ℤ) : Function.Injective (translateZ o) := by
  intro A B e
  have mem (H : Row) (i : ℕ) : o+i ∈ translateZ o H ↔ i ∈ H := by
    rw [translated_iff,and_iff_right (by omega)];simp
  ext i
  rw [← mem _ i,e,mem]

noncomputable def hitsZ (S : Set ℤ) (H : Finset ℤ) := by
  classical
  exact #(H.filter (· ∈ S))

noncomputable def holesZ (S : Set ℤ) (H : Finset ℤ) (j : ℤ) := by
  classical
  exact #(H.filter (fun i => i ∉ S ∧ i%2=j))

noncomputable def creditZ (S : Set ℤ) (H : Finset ℤ) :=
  max (hitsZ S H) (#H-3*min (holesZ S H 0) (holesZ S H 1))

lemma translate_credit (H : Row) (sub : ∀ i ∈ X, o+(i:ℤ) ∈ S) :
    Budget.credit X H ≤ creditZ S (translateZ o H) := by
  classical
  have a : Budget.num X H ≤ hitsZ S (translateZ o H) := by
    apply card_le_card_of_injOn (fun i : ℕ => o+(i:ℤ))
    · intro i hi
      obtain ⟨u,v⟩ := mem_inter.mp hi
      exact mem_filter.mpr ⟨mem_image_of_mem _ u,sub _ v⟩
    intro x _ y _ e
    dsimp at e;omega
  obtain ⟨j,p,e⟩ := Budget.select X H
  let k := (o+j)%2
  have h : holesZ S (translateZ o H) k ≤ Budget.missing X H j := by
    apply card_le_card_of_injOn (fun x : ℤ => (x-o).toNat)
    · intro x hx
      obtain ⟨g,v,r⟩ := mem_filter.mp hx
      obtain ⟨l,t⟩ := translated_iff.mp g
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨t,fun m => v ?_⟩,?_⟩
      · have := sub _ m
        rwa [show o+↑(x-o).toNat=x by omega] at this
      unfold k at r;omega
    intro x hx y hy g
    have := (translated_iff.mp (mem_filter.mp hx).1).1
    have := (translated_iff.mp (mem_filter.mp hy).1).1
    dsimp at g;omega
  have b : min (holesZ S (translateZ o H) 0) (holesZ S (translateZ o H) 1) ≤ Budget.err X H := by
    rw [e]
    apply le_trans _ h
    have : k=0 ∨ k=1 := by unfold k;omega
    rcases this with g|g <;> rw [g]
    · exact min_le_left _ _
    exact min_le_right _ _
  have size : #(translateZ o H)=#H := card_image_of_injective _ (by intro i j e;dsimp at e;omega)
  unfold Budget.credit creditZ
  omega
end CycleLengths.Raise
