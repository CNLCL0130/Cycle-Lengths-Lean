import CycleLengths.PieceJoin
import CycleLengths.StarEstimate

namespace CycleLengths.Segment
open SimpleGraph Finset Raise Mesh
open scoped Pointwise
variable {V : Type*} {G : SimpleGraph V} {n a b c Q l t i j M : ℕ} {P : Segment G n}
  {I : Finset ℕ} {z : ℕ → ℕ} {E : ℕ → Row} {J : Row} {β : ℚ}

def Jump (P : Segment G n) (i a b s : ℕ) : Prop :=
  s=0 ∨ ∃ u v, a ≤ u ∧ u+s+2=v ∧ v ≤ b ∧ G.Adj (P.v u) (P.v i) ∧ G.Adj (P.v i) (P.v v)

lemma jump_choices [NeZero M] (slots : Slots I z l t Q) (cell : J=Ico l (l+c))
    (bd : t ≤ c) (hi : i ∈ I) (edges : ∀ p ∈ J ∩ E i, G.Adj (P.v p) (P.v i))
    {s : ℕ} (hs : s ∈ choices (rightSets M β J Q z E) (leftSets M β J Q z E) i) :
    P.Jump i (z i-1-Q) (z i+Q-1) s := by
  rcases mem_insert.mp hs with h|h
  · exact Or.inl h
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
  obtain ⟨xx,xl⟩ := mem_filter.mp hx
  obtain ⟨yy,yl⟩ := mem_filter.mp hy
  have := mem_range.mp xx
  have := mem_range.mp yy
  have := slots.left i hi
  have := slots.right i hi
  refine Or.inr ⟨z i-2-y,z i+x,by omega,by omega,by omega,edges _ ?_,(edges _ ?_).symm⟩
  · exact mem_inter.mpr ⟨by rw [cell,mem_Ico];omega,leaves_sub yl⟩
  exact mem_inter.mpr ⟨by rw [cell,mem_Ico];omega,leaves_sub xl⟩

theorem detours {S : ℕ → Row} {s : ℕ} (ab : a ≤ b) (bn : b ≤ n)
    (later : ∀ i ∈ I, b < i ∧ i ≤ n) (slots : Slots I z l t Q)
    (lo : ∀ i ∈ I, a ≤ z i-1-Q) (up : ∀ i ∈ I, z i+Q-1 ≤ b)
    (edges : ∀ i ∈ I, ∀ w ∈ S i, P.Jump i (z i-1-Q) (z i+Q-1) w)
    (hs : s ∈ ∑ i ∈ I, S i) :
    ∃ k, a+k+s=b ∧ P.Piece a b k (fun x => a ≤ x ∧ x ≤ b ∨ x ∈ I) := by
  induction I using Finset.strongInductionOn generalizing a s with
  | _ I ih =>
    by_cases ne : I.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne,sum_empty] at hs
      have : s=0 := by simpa using hs
      exact ⟨b-a,by omega,(P.straight ab bn).weaken (fun _ h => Or.inl h)⟩
    obtain ⟨i,hi,mn⟩ := exists_min_image I z ne
    have sub := erase_subset i I
    have slots' : Slots (I.erase i) z l t Q :=
      ⟨fun j h => slots.left j (sub h),fun j h => slots.right j (sub h),
        fun j h k u => slots.dis j (sub h) k (sub u)⟩
    have rec' (v r) (hv : v ≤ b) (h : ∀ j ∈ I.erase i, v ≤ z j-1-Q)
        (hr : r ∈ ∑ j ∈ I.erase i, S j) :=
      ih (I.erase i) (erase_ssubset hi) hv (fun j hj => later j (sub hj))
        slots' h (fun j hj => up j (sub hj)) (fun j hj => edges j (sub hj)) hr
    rw [← add_sum_erase I S hi] at hs
    obtain ⟨w,hw,r,hr,rfl⟩ := mem_add.mp hs
    rcases edges i hi w hw with eq|⟨u,v,lu,uv,rv,e,f⟩
    · obtain ⟨k,hk,p⟩ := rec' a r ab (fun j hj => lo _ (sub hj)) hr
      exact ⟨k,by omega,p.weaken (fun _ h => h.imp id (fun e => sub e))⟩
    have lb := lo i hi
    have ub := up i hi
    have h (j) (hj : j ∈ I.erase i) : v ≤ z j-1-Q := by
      have := mn j (sub hj)
      have := slots.dis i hi j (sub hj) (mem_erase.mp hj).1.symm
      omega
    obtain ⟨k,hk,p⟩ := rec' v r (by omega) h hr
    have bi := later i hi
    have q := (P.straight (show a ≤ u by omega) (by omega)).link e (P.point bi.2) (by
      intro x hx he
      change x=i at he
      omega)
    have g := q.link f p (by
      intro x hx hy
      change (a ≤ x ∧ x ≤ u ∨ x=i) at hx
      rcases hy with h|h
      · omega
      have := later x (sub h)
      have := (mem_erase.mp h).1
      omega)
    refine ⟨_,?_,g.weaken ?_⟩
    · omega
    intro x hx
    change (a ≤ x ∧ x ≤ u ∨ x=i) ∨ (v ≤ x ∧ x ≤ b ∨ x ∈ I.erase i) at hx
    rcases hx with (h|rfl)|(h|h)
    · left;omega
    · exact Or.inr hi
    · left;omega
    exact Or.inr (sub h)
end CycleLengths.Segment
