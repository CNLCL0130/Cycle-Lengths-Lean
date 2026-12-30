import CycleLengths.Regularize
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M : Row} {f σ : ℕ → ℕ} {n r i j x y z a b c d : ℕ}
    {ε η u v : ℚ}

structure Board (N : ℕ) (H : Row) (σ : ℕ → ℕ) : Prop where
  inv : Function.Involutive σ
  fit : ∀ i ∈ H, i<N ∧ σ i<N
  tail : ∀ i ∈ H, σ i ∉ H

def activeEnds (H : Row) (σ : ℕ → ℕ) := H ∪ H.image σ

lemma Board.live (s : Board n H σ) : i ∈ activeEnds H σ ↔ i ∈ H ∨ σ i ∈ H := by
  rw [activeEnds,mem_union]
  refine or_congr_right ⟨?_,fun h => mem_image.mpr ⟨_,h,s.inv _⟩⟩
  intro h
  obtain ⟨_,m,rfl⟩ := mem_image.mp h
  rwa [s.inv _]

lemma Board.flip (s : Board n H σ) (l : i ∈ activeEnds H σ) : σ i ∈ activeEnds H σ := by
  rw [s.live,s.inv _]
  exact (s.live.mp l).symm

lemma Board.fits (s : Board n H σ) (l : i ∈ activeEnds H σ) : i<n := by
  rcases s.live.mp l with h|h
  · exact (s.fit _ h).1
  have u := (s.fit _ h).2
  rwa [s.inv _] at u

lemma Board.toggle (s : Board n H σ) (l : i ∈ activeEnds H σ) : i ∉ H ↔ σ i ∈ H :=
  ⟨fun m => (s.live.mp l).resolve_left m,fun h m => s.tail _ m h⟩

structure Corresponds (n : ℕ) (T : Row) (f σ : ℕ → ℕ) : Prop where
  arrows : Arrows n T f
  board : Board (2*n) (tokens T f) σ
  forward : ∀ i ∈ T, σ (location T f i)=onHead T f i
  back : ∀ i ∈ T, σ (onHead T f i)=location T f i

theorem Arrows.board (ar : Arrows n T f) : ∃ σ, Corresponds n T f σ := by
  classical
  let P := T.image (location T f)
  let H := tokens T f
  have a (x) (h : x ∈ P) : ∃ i, i ∈ T ∧ location T f i=x := mem_image.mp h
  have b (x) (h : x ∈ H) : ∃ i, i ∈ T ∧ onHead T f i=x := mem_image.mp h
  choose! p hp l using a
  choose! q hq m using b
  let σ := fun x => if x ∈ P then onHead T f (p x) else if x ∈ H then location T f (q x) else x
  have fwd (i) (hi : i ∈ T) : σ (location T f i)=onHead T f i := by
    have h : location T f i ∈ P := mem_image_of_mem _ hi
    have eq := (loc_mono T f).injective (l _ h)
    simp only [σ,if_pos h,eq]
  have back (i) (hi : i ∈ T) : σ (onHead T f i)=location T f i := by
    have h : onHead T f i ∈ H := mem_image_of_mem _ hi
    have g : onHead T f i ∉ P := by
      intro z
      obtain ⟨j,_,e⟩ := mem_image.mp z
      exact head_diff hi j e
    have eq := head_inj T f (hq _ h) hi (m _ h)
    simp only [σ,if_neg g,if_pos h,eq]
  refine ⟨σ,ar,⟨?_,?_,?_⟩,fwd,back⟩
  · intro x
    by_cases u : x ∈ P
    · obtain ⟨i,h,rfl⟩ := mem_image.mp u
      rw [fwd _ h,back _ h]
    by_cases v : x ∈ H
    · obtain ⟨i,h,rfl⟩ := mem_image.mp v
      rw [back _ h,fwd _ h]
    simp [σ,u,v]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [back _ hi]
    exact (ar.matching.fit _ hi).symm
  intro x hx z
  obtain ⟨i,h,rfl⟩ := mem_image.mp hx
  rw [back _ h] at z
  obtain ⟨j,k,e⟩ := mem_image.mp z
  exact head_diff k _ e.symm

def inbound (H : Row) (σ : ℕ → ℕ) (I : Row) :=
  (I ∩ H).filter fun i => σ i ∉ I

def linksTo (H : Row) (σ : ℕ → ℕ) (I J : Row) :=
  (I ∩ activeEnds H σ).filter fun i => σ i ∈ J

def balance (H I : Row) : ℚ := (#(I ∩ H) : ℚ)-#(I \ H)
def pressure (H : Row) (ε : ℚ) (I : Row) : ℚ := (#(I ∩ H):ℚ)-(1+ε)*#(I \ H)
def debt (H : Row) (σ : ℕ → ℕ) (ε : ℚ) (I : Row) : ℚ :=
  (#(inbound H σ I):ℚ)-(1+ε)*#(I \ H)

lemma debt_le (H σ ε I) : debt H σ ε I ≤ pressure H ε I :=
  sub_le_sub (Nat.cast_le.mpr (card_filter_le _ _)) le_rfl

lemma pressure_le (H ε I) (h : (0:ℚ) ≤ ε) : pressure H ε I ≤ balance H I := by
  unfold pressure balance
  linarith [mul_nonneg h (Nat.cast_nonneg (α:=ℚ) #(I \ H))]

lemma balance_eq (H I) : balance H I=(#I:ℚ)-2*#(I \ H) := by
  have h : (#(I \ H):ℚ)+#(I ∩ H)=#I := by exact_mod_cast card_sdiff_add_card_inter I H
  unfold balance;linarith

lemma pressure_eq (H ε I) : pressure H ε I=(#I:ℚ)-(2+ε)*#(I \ H) := by
  have h := balance_eq H I
  unfold balance at h
  unfold pressure;linarith
end CycleLengths.Shorten
