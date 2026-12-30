import CycleLengths.Stretch
namespace CycleLengths.Example
open Finset SimpleGraph
variable {n a b i j k l x y z m s r p u : ℕ} {f h : ℕ → ℕ} {R : ℕ → ℕ → Prop}
  {G : SimpleGraph (Fin (n+1))} {C : RingOrder G l}

def corePairs (r : ℕ) := (((range r) ×ˢ (range r)).image
  (fun (x : ℕ × ℕ) => (2*x.1,2*x.2+1))).erase (0,2*r-1)
def tailPairs (n r : ℕ) := insert (0,n) ((Ico (2*r-1) n).image (fun i => (i,i+1)))
def pairs (n r : ℕ) := corePairs r ∪ tailPairs n r

lemma core_mem : (x,y) ∈ corePairs r ↔
    x<2*r ∧ y<2*r ∧ x%2=0 ∧ y%2=1 ∧ ¬(x=0 ∧ y+1=2*r) := by
  simp only [corePairs,mem_erase,ne_eq,mem_image,Prod.exists,mem_product,mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨a,i,j,⟨b,c⟩,d,e⟩;omega
  intro h
  exact ⟨by omega,x/2,y/2,by omega⟩

lemma tail_mem : (x,y) ∈ tailPairs n r ↔
    (x=0 ∧ y=n) ∨ (2*r-1 ≤ x ∧ x<n ∧ y=x+1) := by
  simp only [tailPairs,mem_insert,Prod.mk.injEq,mem_image,mem_Ico]
  exact or_congr_right ⟨by rintro ⟨i,a,rfl,rfl⟩;omega,fun h => ⟨x,by omega⟩⟩

lemma pair_mem : (x,y) ∈ pairs n r ↔
    (x<2*r ∧ y<2*r ∧ x%2=0 ∧ y%2=1 ∧ ¬(x=0 ∧ y+1=2*r)) ∨
    (x=0 ∧ y=n) ∨ (2*r-1 ≤ x ∧ x<n ∧ y=x+1) := by
  rw [pairs,mem_union,core_mem,tail_mem]

lemma pairs_count (u : 6 ≤ r) (size : n+1=2*r+r^2) : #(pairs n r)=2*r^2 := by
  have big : 2*r ≤ n := by have := Nat.mul_le_mul u u;rw [sq] at size;omega
  let f : ℕ × ℕ → ℕ × ℕ := fun x => (2*x.1,2*x.2+1)
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨a,b⟩ e
    simp only [f,Prod.mk.injEq] at e ⊢;omega
  have first : #(corePairs r)=r^2-1 := by
    have e : (0,2*r-1) ∈ ((range r) ×ˢ (range r)).image f :=
      mem_image.mpr ⟨(0,r-1),by simp only [mem_product,mem_range];omega,
        by apply Prod.ext <;> dsimp [f]; omega⟩
    rw [corePairs,card_erase_of_mem e,card_image_of_injective _ inj,card_product,card_range,sq]
  have last : #(tailPairs n r)=r^2+1 := by
    have a : (0,n) ∉ (Ico (2*r-1) n).image (fun i => (i,i+1)) := by
      simp only [mem_image,mem_Ico,Prod.mk.injEq];rintro ⟨i,h,l⟩;omega
    rw [tailPairs,card_insert_of_not_mem a,card_image_of_injective _
      (fun _ _ e => (Prod.mk.inj e).1),Nat.card_Ico];omega
  have dis : Disjoint (corePairs r) (tailPairs n r) := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ a b
    rw [core_mem] at a
    rw [tail_mem] at b;omega
  rw [pairs,card_union_of_disjoint dis,first,last];omega

lemma pairs_unique (u : 6 ≤ r) (big : 2*r ≤ n) (a : (x,y) ∈ pairs n r) :
    x ≤ n ∧ y ≤ n ∧ x ≠ y ∧ (y,x) ∉ pairs n r := by
  rw [pair_mem] at a
  rw [pair_mem];omega

set_option maxHeartbeats 900000 in
lemma bridge_pairs (u : 6 ≤ r) (big : 2*r ≤ n) (a : x ≤ n) (b : y ≤ n) :
    (link (bridge r) x y ∨ across n x y) ↔ (x,y) ∈ pairs n r ∨ (y,x) ∈ pairs n r := by
  rw [pair_mem,pair_mem]
  unfold link bridge across
  constructor
  · rintro ((e|e)|(e|e)) <;> omega
  rintro ((e|e|e)|(e|e|e)) <;> omega
end CycleLengths.Example
