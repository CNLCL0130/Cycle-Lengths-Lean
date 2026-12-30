import CycleLengths.Projections
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι κ : Type*} {S A : Finset ι} {X Y : ι → ℕ} {C : ι → κ}
  {b r n : ℕ} {D F : Row} {O : κ → Bool}

lemma count_codes [DecidableEq κ] (S : Finset ι) (C : ι → κ) (X Y : ι → ℕ) (D : Row) :
    #(S.image (square C X Y D)) ≤ #(S.image C)*(#D+1)^2 := by
  let U := range (#D+1)
  have sub : S.image (square C X Y D) ⊆ S.image C ×ˢ U ×ˢ U := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hi,mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (level_le _ _)),mem_range.mpr (Nat.lt_succ_of_le (level_le _ _))⟩⟩
  simpa only [U,card_product,card_range,pow_two] using card_le_card sub

lemma InBoxes.finer [DecidableEq κ] (h : InBoxes S C X Y O b) (D : Row) :
    InBoxes S (square C X Y D) X Y (fun z => O z.1) b := by
  intro i hi
  apply (h i hi).sub
  intro j hj
  obtain ⟨m,e⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨m,(square_status e).1⟩

theorem two_meshes [DecidableEq ι] [DecidableEq κ] (m : Matching S X Y n)
    (d : Dedicated S C X Y D) (a : InBoxes S C X Y O b) (F : Row) (r : ℕ) :
    let B := square C X Y D
    ∃ A ⊆ S, #(S \ A) ≤ (#(S.image C)*(3*#D)+3*#F)*(2*(b+r)+1) ∧
      #(A.image B) ≤ #(S.image C)*(#D+1)^2 ∧
      #(A.image (square B X Y F)) ≤ 2*#F+#(A.image B) ∧
      ApartBoxes A B X Y r ∧ margins A X Y F (b+r) ∧
      Separated A B X Y (fun z => O z.1) F r := by
  classical
  intro B
  obtain ⟨T,u,c,m₁,h,g⟩ := trim_each m a D r
  have v : ApartBoxes T B X Y r := preliminary (d.sub u) m₁ h g
  obtain ⟨A,t,p,l,y,z⟩ := thin (m.sub u) (v.left.single F) (v.right.single F) ((a.sub u).finer D) r
  have s := Subset.trans t u
  have w := v.sub t
  refine ⟨A,s,?_,(card_le_card (image_subset_image s)).trans (count_codes S C X Y D),
    total_squares (w.left.single F) (w.right.single F) y,w,l,fun _ hi _ hj => square_spans l y z hi hj⟩
  have := card_sdiff_add_card_eq_card u
  have := card_sdiff_add_card_eq_card t
  have := card_sdiff_add_card_eq_card s
  rw [Nat.add_mul,Nat.mul_assoc #(S.image C)]
  omega

/-- Pair labels consist of the left and right target blocks. A preliminary
cell is not shared across two rectangles when each endpoint in the cell has
the same partner block. -/
def endpoint (X Y : ι → ℕ) (i : ι × Bool) := if i.2 then Y i.1 else X i.1

def opposite (i : ι × Bool) := (i.1,!i.2)

def directions (S : Finset ι) := S ×ˢ (univ : Finset Bool)

lemma direction {i : ι} (hi : i ∈ S) (p : Bool) : (i,p) ∈ directions S :=
  mem_product.mpr ⟨hi,mem_univ _⟩

def targets (X Y : ι → ℕ) (g : ℕ → ℕ) (i : ι) := (g (X i),g (Y i))

lemma dedicated {g : ℕ → ℕ}
    (refines : ∀ i ∈ directions S, ∀ j ∈ directions S,
      level D (endpoint X Y i)=level D (endpoint X Y j) → g (endpoint X Y i)=g (endpoint X Y j))
    (partners : ∀ i ∈ directions S, ∀ j ∈ directions S,
      level D (endpoint X Y i)=level D (endpoint X Y j) →
      g (endpoint X Y (opposite i))=g (endpoint X Y (opposite j)))
    (dis : ∀ i ∈ S, g (X i)<g (Y i)) (le : ∀ i ∈ S, X i ≤ Y i) :
    Dedicated S (targets X Y g) X Y D := by
  refine ⟨?_,?_,?_,le⟩
  · intro i hi j hj e
    exact Prod.ext (refines _ (direction hi false) _ (direction hj false) e)
      (partners _ (direction hi false) _ (direction hj false) e)
  · intro i hi j hj e
    exact Prod.ext (partners _ (direction hi true) _ (direction hj true) e)
      (refines _ (direction hi true) _ (direction hj true) e)
  intro i hi j hj e
  have u : g (X i)=g (Y j) := refines _ (direction hi false) _ (direction hj true) e
  have v : g (Y i)=g (X j) := partners _ (direction hi false) _ (direction hj true) e
  have := dis i hi
  have := dis j hj
  omega
end CycleLengths.Shorten
