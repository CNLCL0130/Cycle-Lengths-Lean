import CycleLengths.SpanMesh
import CycleLengths.Deficit
namespace CycleLengths.Mesh
open Finset
variable {ι : Type*} {n q u e d m : ℕ} {S : Finset Row} {E J X : Row}

def Fine (n q e u : ℕ) (S : Finset Row) (E : Row) :=
  ∀ X ∈ S, ∀ J : Row, J ⊆ range n → Interval J → n ≤ u*#J →
    ∀ y, J ⊆ block n (label n q) y → ¬J ⊆ E →
      (e:ℚ)*|mean X J-mean X (block n (label n q) y)| ≤ 1

lemma fine (n q e u S) : Fine n q e u S (exceptions n q e u S) := by
  classical
  intro X hx J sub int size y fit v
  by_contra! h
  have w : J ∈ witnesses n q e u X :=
    mem_filter.mpr ⟨mem_powerset.mpr sub,sub,int,size,y,fit,h⟩
  exact v fun i hi => mem_biUnion.mpr ⟨X,hx,mem_biUnion.mpr ⟨J,w,hi⟩⟩

theorem refine_line (ι : Type*) (e d m B : ℕ) (U : ℕ → ℕ) (up : ∀ q, 0<U q) :
    ∃ Q : Row, (∀ q ∈ Q, B<q ∧ ∃ j : ℕ, q=2^j) ∧
      ∀ n : ℕ, 0<n → ∀ S : Finset Row, #S ≤ m → ∀ (T : Finset ι) (f : ι → ℕ), #T ≤ n →
      ∃ q ∈ Q, ∃ E ⊆ range n, d*#E ≤ n ∧ #(starts E) ≤ U q ∧
        Fine n q e (U q) S E ∧ d*#(linkBand n q (U q) T f) ≤ n := by
  obtain ⟨Q,g,w⟩ := scales_aux ι e d m U up d B
  refine ⟨Q,g,?_⟩
  intro n hn S hS T f t
  obtain ⟨q,hq,a,b⟩ := w n hn S hS T f (Nat.mul_le_mul_left d t)
  refine ⟨q,hq,_,?_,a,components hn _ _ _ _,fine _ _ _ _ _,b⟩
  intro x hx
  obtain ⟨J,m,_,s,_⟩ := exception_cover hx
  exact s m
end CycleLengths.Mesh

namespace CycleLengths.Shorten
open Finset Mesh
variable {n q e u a b : ℕ} {T I J E : Row} {f : ℕ → ℕ} {α β ε : ℚ}

def stretch (T : Row) (f : ℕ → ℕ) (a b : ℕ) := Ico (location T f a) (location T f b)

lemma stretch_size (l : a ≤ b) (T f) : #(stretch T f a b)=width T f (Ico a b) := by
  rw [stretch,Nat.card_Ico,exact_width _ _ l,Nat.add_sub_cancel_left]

lemma vertices_stretch (bnd : b ≤ n) (T f) :
    stretch T f a b ∩ vertices n T f=(Ico a b).image (location T f) := by
  ext x
  constructor
  · intro h
    obtain ⟨g,u⟩ := mem_inter.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    obtain ⟨l,r⟩ := mem_Ico.mp g
    exact mem_image.mpr ⟨i,mem_Ico.mpr ⟨(loc_mono T f).le_iff_le.mp l,
      (loc_mono T f).lt_iff_lt.mp r⟩,rfl⟩
  intro h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨l,r⟩ := mem_Ico.mp hi
  exact mem_inter.mpr ⟨mem_Ico.mpr ⟨(loc_mono T f).monotone l,loc_mono T f r⟩,
    mem_image_of_mem _ (mem_range.mpr (r.trans_le bnd))⟩

lemma head_density (l : a ≤ b) (r : b ≤ n) (T f) :
    mean (vertices n T f) (stretch T f a b)*width T f (Ico a b) = (#(Ico a b):ℚ) := by
  rw [← stretch_size l,Raise.card_mean,vertices_stretch r,card_image_of_injective _ (loc_mono T f).injective]

def gapRatio (ε : ℚ) := ε/(4+ε)
def drift (ε : ℚ) := gapRatio ε/2

lemma ratio (ep : 0<ε) : 0<drift ε ∧ drift ε ≤ 1 ∧ (4+ε)*(2*drift ε)=ε := by
  unfold drift gapRatio
  refine ⟨div_pos (div_pos ep (by linarith)) (by norm_num),?_,?_⟩
  · apply (div_le_iff₀ (by norm_num : (0:ℚ)<2)).mpr
    apply (div_le_iff₀ (by linarith : 0<4+ε)).mpr
    linarith
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℚ) ≠ 0),mul_div_cancel₀ _ (by linarith : 4+ε ≠ 0)]

lemma classify (ep : 0<ε) (small : ε ≤ 1) (reg : |β-α| ≤ drift ε/3) :
    (2 ≤ (4+ε)*α → 1-(2+ε)*β ≤ -drift ε) ∧
    ((4+ε)*α ≤ 2 → drift ε ≤ 1-2*β) := by
  obtain ⟨p,_,w⟩ := ratio ep
  obtain ⟨lo,hi⟩ := abs_le.mp reg
  have den : 0<4+ε := by linarith
  have l : (2+ε)*(drift ε/3) ≤ drift ε := by
    nlinarith
  constructor
  · intro h
    have a : 1+2*drift ε ≤ (2+ε)*α := by
      apply le_of_mul_le_mul_left _ den
      linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2+ε)]
    linarith [mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ 2+ε)]
  intro h
  have a : 2*drift ε ≤ 1-2*α := by
    apply le_of_mul_le_mul_left _ den
    linarith
  linarith
end CycleLengths.Shorten
