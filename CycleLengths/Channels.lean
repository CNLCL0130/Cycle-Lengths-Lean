import CycleLengths.Fringes
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}

def channel (S : Row) (σ tag : ℕ → ℕ) (a b : ℕ) :=
  S.filter fun x => tag x=a ∧ tag (σ x)=b

lemma channel_mem : i ∈ channel S σ tag a b ↔ i ∈ S ∧ tag i=a ∧ tag (σ i)=b := mem_filter

structure Net (H : Row) (σ : ℕ → ℕ) (M F : Row) (ε : ℚ) (r m L b : ℕ)
    (S : Row) (tag : ℕ → ℕ) (pieces : ℕ → Row) : Prop where
  home : ∀ i ∈ S, i ∈ pieces (tag i)
  safe : ∀ i ∈ S, σ i ∈ S ∧ canUse H F σ i ∧ tag i ≠ tag (σ i)
  patch : ∀ a, Patch M m (pieces a)
  apart : ∀ a c, a ≠ c → remote r (pieces a) (pieces c)
  neg : ∀ a c, NegPairs H σ ε L b (channel S σ tag a c)

lemma Net.casts (h : Net H σ M F ε r m L b S tag pieces)
    (v : i ∈ channel S σ tag a c) : castsTo H F σ (pieces a) (pieces c) i := by
  obtain ⟨k,rfl,rfl⟩ := channel_mem.mp v
  obtain ⟨p,q,_⟩ := h.safe i k
  exact ⟨h.home i k,h.home _ p,q,(h.safe _ p).2.1,rfl⟩

lemma Net.ne (h : Net H σ M F ε r m L b S tag pieces)
    (v : i ∈ channel S σ tag a c) : a ≠ c := by
  obtain ⟨k,rfl,rfl⟩ := channel_mem.mp v
  exact (h.safe i k).2.2

lemma Net.remote (h : Net H σ M F ε r m L b S tag pieces)
    (v : i ∈ channel S σ tag a c) : CycleLengths.Shorten.remote r (pieces a) (pieces c) :=
  h.apart _ _ (h.ne v)

lemma Net.flip (h : Net H σ M F ε r m L b S tag pieces) (s : Board n H σ)
    (v : i ∈ channel S σ tag a c) : σ i ∈ channel S σ tag c a := by
  obtain ⟨k,rfl,rfl⟩ := channel_mem.mp v
  exact channel_mem.mpr ⟨(h.safe i k).1,rfl,by rw [s.inv]⟩

def Padding (S D : Row) (σ tag : ℕ → ℕ) (r b : ℕ) :=
  ∀ a c, ∀ i ∈ channel S σ tag a c, i ∉ D → buffered (channel S σ tag a c) σ r b i

lemma Net.padding (h : Net H σ M F ε r m L b S tag pieces) (s : Board n H σ) (l : r<b) :
    ∃ D : Row, #D ≤ #(S.image tag)^2*(12*b) ∧ Padding S D σ tag r b := by
  let labels := S.image tag
  let W := labels ×ˢ labels
  have aux (i : ℕ × ℕ) : ∃ D : Row, #D ≤ 12*b ∧
      ∀ j ∈ channel S σ tag i.1 i.2, j ∉ D → buffered (channel S σ tag i.1 i.2) σ r b j := by
    let Q := channel S σ tag i.1 i.2
    have p : Q ⊆ activeEnds H σ := fun _ v => (h.casts v).2.2.1.1
    have e (x) (hx : x ∈ Q) (v : σ x ∈ Q) : False :=
      disjoint_left.mp (h.remote hx).dis (h.casts v).1 (h.casts hx).2.1
    obtain ⟨D,_,t,z⟩ := fringe s p e l
    exact ⟨D,t,z⟩
  choose R t z using aux
  have size : #W=#(S.image tag)^2 := by simp only [W,labels,card_product,pow_two]
  refine ⟨W.biUnion R,by rw [← size];exact card_biUnion_le_card_mul _ _ _ (fun i _ => t i),?_⟩
  intro a c i v o
  have k := v
  obtain ⟨y,rfl,rfl⟩ := channel_mem.mp k
  have w : (tag i,tag (σ i)) ∈ W :=
    mem_product.mpr ⟨mem_image_of_mem _ y,mem_image_of_mem _ (h.safe _ y).1⟩
  exact z _ i v (fun e => o (mem_biUnion.mpr ⟨_,w,e⟩))

lemma Net.channels (h : Net H σ M F ε r m L b S tag pieces) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (tiny : 4*L*u < b) (l : r<b) (z : Padding S D σ tag r b)
    (ne : c ≠ d) :
    CycleLengths.Shorten.remote r (channel S σ tag a c \ D) (channel S σ tag a d \ D) := by
  rcases (channel S σ tag a c \ D).eq_empty_or_nonempty with e|⟨x,hx⟩
  · exact .inl (by simp [precedes,e])
  rcases (channel S σ tag a d \ D).eq_empty_or_nonempty with e|⟨y,hy⟩
  · exact .inl (by simp [precedes,e])
  have v := h.remote (mem_sdiff.mp hx).1
  have w := h.remote (mem_sdiff.mp hy).1
  rcases cyclic_order v w (h.apart _ _ ne) with k|k
  · refine .inr ?_
    intro j hj i hi
    exact o.separate s (h.patch _) (h.patch _) (h.patch _) k v w
      (fun _ e => h.casts e) (fun _ e => h.casts e) (h.neg a c) (h.neg a d) tiny l
      (z _ _ i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2) (z _ _ j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2)
  refine .inl ?_
  intro i hi j hj
  exact o.separate s (h.patch _) (h.patch _) (h.patch _) k w v
    (fun _ e => h.casts e) (fun _ e => h.casts e) (h.neg a d) (h.neg a c) tiny l
    (z _ _ j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2) (z _ _ i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
end CycleLengths.Shorten
