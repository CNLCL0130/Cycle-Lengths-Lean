import CycleLengths.FiveGroups
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι κ : Type*} {S : Finset ι} {X Y U V : ι → ℕ} {s : ℕ → ℕ}
    {d k : ℕ} {i j : ι} {A B : ι → κ} {K : Finset κ}

def pairsAt [DecidableEq κ] (S : Finset ι) (A B : ι → κ) (U : ι → ℕ) (p : κ × κ × κ) :=
  (S ×ˢ S).filter fun ij => A ij.1=p.1 ∧ A ij.2=p.1 ∧ B ij.1=p.2.1 ∧ B ij.2=p.2.2 ∧ U ij.1=U ij.2

theorem mixed_cells [DecidableEq κ] (S : Finset ι) (A B : ι → κ) (U V : ι → ℕ)
    (fit : ∀ i ∈ S, A i ∈ K ∧ B i ∈ K) :
    ∃ E : Row, #E ≤ #K^3*(3*4^4) ∧ ∀ i ∈ S, ∀ j ∈ S, A i=A j → U i=U j →
      U i ∉ E → V i ∉ E → V j ∉ E →
      Middle (· ∈ pairsAt S A B U (A i,B i,B j)) U V (i,j) := by
  classical
  have one (p : κ × κ × κ) := bad_choices (pairsAt S A B U p)
    (fun a => U a.1) (fun a => V a.1) (fun a => V a.2)
  choose E bound good using one
  let L := K ×ˢ K ×ˢ K
  refine ⟨L.biUnion E,?_,?_⟩
  · have z := card_biUnion_le_card_mul L E _ (fun i _ => bound i)
    simpa only [L,card_product,pow_succ,pow_zero,one_mul,mul_assoc] using z
  intro i hi j hj e l x y z
  let p := (A i,B i,B j)
  have u : p ∈ L := mem_product.mpr ⟨(fit _ hi).1,mem_product.mpr ⟨(fit _ hi).2,(fit _ hj).2⟩⟩
  have w : E p ⊆ L.biUnion E := subset_biUnion_of_mem E u
  have m : (i,j) ∈ pairsAt S A B U p :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,rfl,e.symm,rfl,rfl,l⟩
  have t := good p (i,j) m (fun h => x (w h)) (fun h => y (w h)) (fun h => z (w h))
  exact t.middle (fun _ h => (mem_filter.mp h).2.2.2.2.2) m

theorem unique_target [DecidableEq κ] (S : Finset ι) (A B : ι → κ) (U V : ι → ℕ)
    (fit : ∀ i ∈ S, A i ∈ K ∧ B i ∈ K)
    (refineX : ∀ i ∈ S, ∀ j ∈ S, U i=U j → A i=A j)
    (no : ∀ i ∈ S, ∀ j ∈ S, A i=A j → B i ≠ B j →
      ¬Middle (· ∈ pairsAt S A B U (A i,B i,B j)) U V (i,j)) :
    ∃ E : Row, #E ≤ #K^3*(3*4^4) ∧ ∀ i ∈ S, ∀ j ∈ S, U i=U j →
      U i ∉ E → V i ∉ E → V j ∉ E → B i=B j := by
  obtain ⟨E,h,r⟩ := mixed_cells S A B U V fit
  refine ⟨E,h,?_⟩
  intro i hi j hj eq u v w
  have g := refineX i hi j hj eq
  exact by_contra fun ne => no i hi j hj g ne (r i hi j hj g eq u v w)

theorem select_order [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (C : ι → κ) (X Y U V : ι → ℕ)
    (steps : 0<k) (len : 8*d ≤ k) (shrink : ∀ a < k, s (a+1) ≤ s a)
    (x : resolves S X U (s k)) (y : resolves S Y V (s k))
    (no : ∀ i ∈ S, ¬Ready (cluster S C i) U V i) :
    ∃ a < k, ∃ T ⊆ S, d*#(S \ T) ≤ #S ∧ ∃ r : ι → ℕ,
    ∀ i ∈ T, ∀ j ∈ T, C i=C j → close (s a) (s (a+1)) (X i) (X j) →
    close (s a) (s (a+1)) (Y i) (Y j) →
    r i=r j ∧ (X i+s (a+1) ≤ X j → ¬zig (s (a+1)) (r i) (Y i) (Y j)) := by
  apply rank_selection S C X Y steps len shrink
  intro i _ t
  have p : cluster S C i ⊆ S := filter_subset _ _
  obtain ⟨j,hj,l⟩ := ten (U:=U) (V:=V) t
    (fun a ha b hb => x _ (p ha) _ (p hb)) (fun a ha b hb => y _ (p ha) _ (p hb))
  have e := (mem_filter.mp hj).2
  apply no j (p hj)
  simpa only [cluster,e] using l
end CycleLengths.Shorten
