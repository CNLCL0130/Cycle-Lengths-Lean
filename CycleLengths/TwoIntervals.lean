import CycleLengths.PairChain
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} (C : Tracks G a b)

def swap : Tracks G b a :=
  ⟨C.Q,C.P,fun _ l _ r => (C.sep _ r _ l).symm⟩

noncomputable def covered :=
  #(C.P.vertices ∪ C.P.heads C.Q) + #(C.Q.vertices ∪ C.Q.heads C.P)

variable {C} {t : ℕ}

lemma cost_swap (h : t ∈ C.costs) : t ∈ C.swap.costs := by
  rw [cost_iff] at h ⊢
  obtain ⟨p,q⟩ := h
  rw [add_comm (b:ℤ)]
  have w := q.exchange.swapAxes
  cases p
  · exact ⟨false,w⟩
  exact ⟨true,w⟩

lemma cost_first (h : t ∈ C.P.savings) : t ∈ C.costs := by
  classical
  obtain ⟨_,k,eq,w,p,e,m⟩ := mem_filter.mp h
  have f : C.Leg (C.P.v 0) (C.P.v a) k (span 0 a) void := by
    refine ⟨w,p,by rw [e],?_⟩
    intro x hx
    obtain ⟨i,hi,_,u⟩ := m _ hx
    exact .inl ⟨i,hi,⟨Nat.zero_le _,hi⟩,u⟩
  have g := C.second (Nat.zero_le b) le_rfl
  rw [cost_iff]
  exact ⟨true,k,(b:ℤ)-0,_,_,_,_,by omega,f,g,
    (by intros;contradiction),(by intros;contradiction),(by simp [void]),(by simp [void])⟩

lemma costs_swap (C : Tracks G a b) : C.swap.costs = C.costs :=
  Subset.antisymm (fun _ h => cost_swap (C:=C.swap) h) (fun _ h => cost_swap h)

lemma cover_first (C : Tracks G a b) :
    #(C.P.vertices ∪ C.P.heads C.Q) ≤
      2*#(C.P.joined C.Q) + 224*cost*(#C.costs-1) := by
  have s : C.P.savings ⊆ C.costs := fun _ h => cost_first h
  have le : #C.P.vertices ≤ (200*cost)*(#C.P.savings-1) := by
    by_cases pos : 0 < #C.P.vertices
    · have h := Segment.charge (show 1 ≤ cost by decide)
        (L:=cost) (by
          intro V G a b P Q d
          exact close_induction (#(P.heads Q)+1) ⟨P,Q,d⟩ (P.heads Q)
            (Nat.lt_succ_self _) (Subset.refl _)) C.P pos
      rw [Nat.mul_assoc,Nat.mul_sub,Nat.mul_one]
      omega
    omega
  have v := le.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (card_le_card s) 1))
  have g := C.heads_count
  have := card_union_le C.P.vertices (C.P.heads C.Q)
  rw [Nat.mul_assoc] at v g ⊢
  omega

theorem lemma3_5_first (C : Tracks G a b) :
    C.covered ≤ 4*#(C.P.joined C.Q) + 448*cost*(#C.costs-1) := by
  have h := C.cover_first
  have g := C.swap.cover_first
  rw [costs_swap] at g
  change #(C.Q.vertices ∪ C.Q.heads C.P) ≤ 2*#(C.Q.joined C.P)+_ at g
  have := card_le_card (Segment.joined_reverse C.P C.Q)
  unfold covered
  rw [Nat.mul_assoc] at g h ⊢
  omega
end CycleLengths.Links.Tracks
