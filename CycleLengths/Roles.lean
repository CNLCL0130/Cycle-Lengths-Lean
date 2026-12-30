import CycleLengths.SortChannels
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}

variable {P : Row}

lemma NegPairs.sub (h : NegPairs H σ ε L b S) (k : A ⊆ S) : NegPairs H σ ε L b A :=
  fun _ i _ j => h _ (k i) _ (k j)

lemma NegPairs.reflect (s : Board n H σ) (h : NegPairs H σ ε L b S)
    (k : ∀ i ∈ A, σ i ∈ S) : NegPairs H σ ε L b A := by
  intro i hi j hj l t
  have r : b ≤ apart (σ (σ i)) (σ (σ j)) := by rw [s.inv,s.inv,apart];omega
  have z : negative H σ ε L b (σ i) (σ j) := by
    unfold apart at t
    rcases le_total (σ i) (σ j) with e|e
    · exact h _ (k _ hi) _ (k _ hj) (by omega) r
    exact (h _ (k _ hj) _ (k _ hi) (by omega)
      (by rw [s.inv,s.inv,apart];omega)).symm
  have w := z.flip s
  rwa [s.inv,s.inv] at w

def DenseSide (H : Row) (ε : ℚ) (L : ℕ) (v : ℚ) (Y : Row) :=
  ∀ x ∈ Y, ∀ y ∈ Y, L*pressure H ε (band x y) ≤ -(#(band x y):ℚ)+v

def stripHigh (S D : Row) (σ : ℕ → ℕ) := S.filter fun i => i ∉ D ∧ σ i ∉ D

structure Roles (H : Row) (σ : ℕ → ℕ) (M F : Row) (ε : ℚ) (r m w L : ℕ) (u v : ℚ)
    (P S : Row) (tag : ℕ → ℕ) (pieces : ℕ → Row) : Prop where
  home : ∀ i ∈ S, i ∈ pieces (tag i)
  safe : ∀ i ∈ S, σ i ∈ S ∧ canUse H F σ i ∧ tag i ≠ tag (σ i)
  patch : ∀ a, Patch M m (pieces a)
  apart : ∀ a c, a ≠ c → remote r (pieces a) (pieces c)
  role : ∀ a, DenseSide H ε L v (part S tag a) ∨ Solo H σ P (part S tag a) ε r w L u v

lemma stripHigh_size (s : Board n H σ) (S D : Row) : #(S \ stripHigh S D σ) ≤ 2*#D := by
  have sub : S \ stripHigh S D σ ⊆ D ∪ D.image σ := by
    intro i h
    obtain ⟨x,y⟩ := mem_sdiff.mp h
    by_cases e : i ∈ D
    · exact mem_union_left _ e
    have k : σ i ∈ D := by
      by_contra c
      exact y (mem_filter.mpr ⟨x,e,c⟩)
    exact mem_union_right _ (mem_image.mpr ⟨_,k,s.inv i⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans
    (by rw [two_mul])))

theorem Roles.network (q : Roles H σ M F ε r m w L u v P S tag pieces)
    (s : Board n H σ) (ep : 0 ≤ ε) (sl : Slack r w L t u v)
    (p : 4*coefficient L*(4*w+2+t) ≤ b) (z : 2*v ≤ b) :
    ∃ R ⊆ S, #(S \ R) ≤ 24*coefficient L*#P ∧ Net H σ M F ε r m L b R tag pieces := by
  obtain ⟨D,c,ok⟩ := discard_high n (4*coefficient L) P
  let R := stripHigh S D σ
  have sub : R ⊆ S := filter_subset _ _
  have stable (i) (hi : i ∈ R) : σ i ∈ R := by
    obtain ⟨k,l,r⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(q.safe _ k).1,r,by rwa [s.inv]⟩
  have here {a c i} (h : i ∈ channel R σ tag a c) : i ∈ part S tag a \ D := by
    obtain ⟨v,e,_⟩ := channel_mem.mp h
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub v,e⟩,(mem_filter.mp v).2.1⟩
  have there {a c i} (h : i ∈ channel R σ tag a c) : σ i ∈ part S tag c \ D := by
    obtain ⟨v,_,e⟩ := channel_mem.mp h
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub (stable _ v),e⟩,(mem_filter.mp v).2.2⟩
  have tail (a) : part S tag a ⊆ activeEnds H σ :=
    fun _ h => (q.safe _ (mem_filter.mp h).1).2.1.1
  refine ⟨R,sub,(stripHigh_size s S D).trans (by linarith),fun _ h => q.home _ (sub h),
    fun _ h => ⟨stable _ h,(q.safe _ (sub h)).2⟩,q.patch,q.apart,?_⟩
  intro a c
  rcases q.role a with x|x
  · rcases q.role c with y|y
    · refine dense_twice s ?_ (fun _ hi _ hj => x _ (mem_sdiff.mp (here hi)).1 _ (mem_sdiff.mp (here hj)).1)
        (fun _ hi _ hj => y _ (mem_sdiff.mp (there hi)).1 _ (mem_sdiff.mp (there hj)).1) z
      have inner {i a} (h : i ∈ part S tag a) : i ∈ pieces a := by
        obtain ⟨hi,e⟩ := mem_filter.mp h
        rw [← e];exact q.home _ hi
      intro i hi j hj
      obtain ⟨v,e,f⟩ := channel_mem.mp hi
      have ne : a ≠ c := by rw [← e,← f];exact (q.safe _ (sub v)).2.2
      exact (q.apart _ _ ne).dis.mono
        (band_sub (q.patch _).convex (inner (mem_sdiff.mp (here hi)).1)
          (inner (mem_sdiff.mp (here hj)).1))
        (band_sub (q.patch _).convex (inner (mem_sdiff.mp (there hi)).1)
          (inner (mem_sdiff.mp (there hj)).1))
    exact NegPairs.reflect s (solo_clear s y ep sl p (tail c) ok) (fun _ h => there h)
  exact (solo_clear s x ep sl p (tail a) ok).sub (fun _ h => here h)
end CycleLengths.Shorten
