import CycleLengths.EnlargeStock
namespace CycleLengths.Shorten
open Finset Mesh
variable {n i j k w r p d : ℕ} {s t : Stock} {T M U H S W D F A B Z : Row}
    {f : ℕ → ℕ} {e : Bool} {b : Tip} {Q : Tip → Prop}

def Moves (n : ℕ) (T : Row) (f : ℕ → ℕ) (s : Stock) (w x y : ℕ) :=
  ∃ k ≤ w, ∃ t H, Added n T f k s t H ∧ x ∈ H ∧ y ∈ H

lemma Added.moves (v : Added n T f k s t H) (l : k ≤ w) :
    ∀ x ∈ H, ∀ y ∈ H, Moves n T f s w x y := fun _ a _ b => ⟨_,l,_,_,v,a,b⟩

def family (T : Row) (f : ℕ → ℕ) (A D : Row) (i : ℕ) :=
  cluster A (targets (lowEnd T f) (highEnd T f) (level D)) i

lemma family.sub (T f A D i) : family T f A D i ⊆ A := filter_subset _ _

lemma family.mem (e : Bool) : ∀ j ∈ family T f A D i, ∃ b', bundle T f A D (i,e) (j,b') :=
  fun _ h => ⟨e,(mem_filter.mp h).1,rfl,(mem_filter.mp h).2⟩

lemma Exhibit.count (b : Exhibit n T f (bundle T f A D (i,e)) Q H) (hi : i ∈ A) :
    #(family T f A D i) ≤ 2*Links.cost*#H := by
  obtain ⟨_,_,_,_,_,_,q,h⟩ := b
  exact q.count ⟨_,bundle.self T f D (i:=(i,e)) hi⟩ (family.mem e) h

lemma Exhibit.unit (b : Exhibit n T f (bundle T f A D (i,e)) Q H) (hi : i ∈ A) (sub : A ⊆ T)
    (cap : ∀ x, #(heads T f {x}) ≤ r) (big : 10*(r+1) ≤ #(family T f A D i))
    (v : Added n T f k s t H) (l : k ≤ w) : Two (Moves n T f s w) 1 := by
  obtain ⟨_,_,_,_,_,_,q,h⟩ := b
  exact q.unit ⟨_,bundle.self T f D (i:=(i,e)) hi⟩ (family.mem e) ⟨_,h,v.moves l⟩
    (Subset.trans (family.sub _ _ _ _ _) sub) cap big

lemma dest_chosen (e : Bool) (z : e ≠ tailSide T f i) : dest T f (i,e)=i := by
  cases e <;> simp [dest,site,opposite] <;> cases h : tailSide T f i <;> simp [h] at z ⊢

lemma Exhibit.same (b : Exhibit n T f (bundle T f A D (i,e)) Q H)
    (hi : i ∈ A) (hj : j ∈ A) (ij : i ≤ j)
    (eq : targets (lowEnd T f) (highEnd T f) (level D) i=targets (lowEnd T f) (highEnd T f) (level D) j)
    (z : tailSide T f i=tailSide T f j)
    (v : Added n T f k s t H) (l : k ≤ w) : Two (Moves n T f s w) (j-i) := by
  obtain ⟨_,_,_,_,_,_,q,h⟩ := b
  have x := q.same ⟨_,h,v.moves l⟩ (bundle.self _ _ _ (i:=(i,e)) hi)
    (show bundle T f A D (i,e) (j,e) from ⟨hj,rfl,eq.symm⟩)
  have d : apart i j=j-i := by unfold apart;omega
  by_cases p : e=tailSide T f i
  · have a := x.1
    rw [show site T f (i,e)=i by rw [p,site_chosen],
      show site T f (j,e)=j by rw [p,z,site_chosen],d] at a
    exact a
  have a := x.2
  rw [dest_chosen e p,dest_chosen e (show e ≠ tailSide T f j by rwa [← z]),d] at a
  exact a

lemma Exhibit.cross (b : Exhibit n T f (bundle T f A D (i,tailSide T f i))
    (bundle T f A D (j,tailSide T f j)) H) (hi : i ∈ A) (hj : j ∈ A) (ij : i ≤ j)
    (v : Added n T f k s t H) (l : k ≤ w) : Two (Moves n T f s w) (j-i) := by
  obtain ⟨_,_,_,_,_,_,q,h⟩ := b
  have x := q.cross ⟨_,h,v.moves l⟩ (bundle.self _ _ _ (i:=(i,_)) hi)
    (bundle.self _ _ _ (i:=(j,_)) hj)
  rw [site_chosen,site_chosen,show apart i j=j-i by unfold apart;omega] at x
  exact x
end CycleLengths.Shorten
