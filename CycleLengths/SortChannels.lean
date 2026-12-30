import CycleLengths.ChannelsApart
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {ι : Type*} {R : Finset ι} {X₁ X₂ : ι → ℕ} {G : ι → BoxName}

def sortingCost (n k b r : ℕ) := n^2*(12*b) + 3*k*(2*(b+r)+1)

theorem Net.sort [DecidableEq ι] (h : Net H σ M F ε r m L b S tag pieces) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (tiny : 4*L*u < b) (l : r<b)
    (mat : Matching R X₁ X₂ n) (home : ∀ i ∈ R, X₁ i ∈ S)
    (e : ∀ i ∈ R, X₁ i<X₂ i) (link : ∀ i ∈ R, σ (X₁ i)=X₂ i) (k : ℕ) :
    ∃ A ⊆ R, #(R \ A) ≤ sortingCost #(S.image tag) k b r ∧
      ∃ G : ι → BoxName, Sorted A X₁ X₂ G (ticks n k) #(A.image G) r ∧
        #(A.image G) ≤ #(S.image tag)^2 ∧ freeSides A G X₁ M ∧ freeSides A G X₂ M := by
  obtain ⟨D,d,pad⟩ := h.padding s l
  let T := R \ touch R X₁ X₂ D
  let G := fun i => codeEnd tag σ (X₁ i)
  have sub : T ⊆ R := sdiff_subset
  have air : #(R \ T) ≤ #(S.image tag)^2*(12*b) :=
    (remove_cost _ _).trans ((mat.touch_count _).trans d)
  have ep (i) (hi : i ∈ T) : X₁ i<σ (X₁ i) := by rw [link _ (sub hi)];exact e _ (sub hi)
  have eq (i) (hi : i ∈ T) := link i (sub hi)
  have a : Bundle S D σ tag T G X₁ := fun i hi =>
    ⟨home _ (sub hi),fun t => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨sub hi,.inl t⟩),rfl⟩
  have c : Bundle S D σ tag T G X₂ := by
    intro i hi
    refine ⟨by rw [← eq _ hi];exact (h.safe _ (a _ hi).1).1,
      fun t => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨sub hi,.inr t⟩),?_⟩
    rw [← eq _ hi,codeEnd,s.inv,if_neg (not_lt_of_ge (ep _ hi).le)]
    exact if_pos (ep i hi)
  have v := h.outside s o tiny l pad a c ep eq
  have z := h.inside s o tiny l a ep eq
  have clear := h.freeL a (fun _ hi _ hj l => (oriented_tags a ep eq hi hj l).1)
  have clear' := h.freeL c (fun _ hi _ hj l => (oriented_tags a ep eq hi hj l).2)
  let W := ticks n k
  obtain ⟨A,t,size,g,x,y⟩ := thin (mat.sub sub) (v.left.single W) (v.right.single W) z r
  have v' := v.sub t
  have sq := total_squares (v'.left.single W) (v'.right.single W) x
  refine ⟨A,Subset.trans t sub,?_,G,⟨le_refl _,sq,v',_,fun _ hi _ hj => square_spans g x y hi hj⟩,
    (card_le_card (image_subset_image t)).trans (bundle_count a c ep eq),
    fun _ hi _ hj => clear _ (t hi) _ (t hj),fun _ hi _ hj => clear' _ (t hi) _ (t hj)⟩
  rw [sdiff_chain sub t]
  exact Nat.add_le_add air (size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ticks_bound _ _))))

lemma sorting_mono {i j k b r : ℕ} (h : i ≤ j) : sortingCost i k b r ≤ sortingCost j k b r :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)) _

theorem Net.pack [DecidableEq ι] (h : Net H σ M F ε r m L b S tag pieces) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (tiny : 4*L*u < b) (l : r<b)
    {T A B : Finset ι} (mat : Matching T X₁ X₂ n)
    (a : A ⊆ T) (c : B ⊆ T) (dis : Disjoint A B)
    (home : ∀ i ∈ A, X₁ i ∈ S)
    (e : ∀ i ∈ A, X₁ i<X₂ i) (link : ∀ i ∈ A, σ (X₁ i)=X₂ i)
    (short : ∀ i ∈ B, room k d*(X₂ i-X₁ i)<n)
    (size : d ≤ k) (groups : (d*(#(S.image tag)^2+1))^2 ≤ k)
    (cost : d*(#(T \ (A ∪ B))+sortingCost #(S.image tag) k b r) ≤ 9*n) :
    BoxPacking T X₁ X₂ M n d r k := by
  obtain ⟨Y,y,w,G,v,x,f,g⟩ := h.sort s o tiny l (mat.sub a) home e link k
  refine ⟨size,Y,Subset.trans y a,B,c,dis.mono_left y,?_,short,G,v,
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ x)) 2).trans groups,f,g⟩
  rw [take_short a c dis y]
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left w _)).trans cost
end CycleLengths.Shorten
