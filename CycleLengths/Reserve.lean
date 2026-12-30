import CycleLengths.Restrict
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh
variable {V : Type*} {G : SimpleGraph V} {n a b j y q p B : ℕ} {P : Segment G n}
  {I F : Row} {A : ℕ → ℕ}

/-- Uniform estimates for the contribution from the single intervals of modulus
one or two. B bounds the discarded savings at a cut. -/
structure Reserve (P : Segment G n) (F : Row) (A : ℕ → ℕ) (B : ℕ) : Prop where
  zero : A 0=0
  mono : Monotone A
  bound : ∀ t ≤ n, A t ≤ t
  step : ∀ s t, s ≤ t → t ≤ n → A t + #(Ico s t ∩ F) + s ≤ A s + t + B
  near : ∀ s t, s ≤ t → t ≤ n →
    ∃ r, P.Saving s t r ∧ A s+r ≤ A t ∧ A t ≤ A s+r+B
  fill : ∀ t ≤ n, ∃ E : Row, #E ≤ B ∧
    ∀ r ≤ A t, r%2=0 → r ∉ E → P.Saving 0 t r

def startPos (n q y : ℕ) (A : ℕ → ℕ) := n-q-y+A y

lemma Reserve.growth (h : P.Reserve F A B) (ab : a ≤ b) (bn : b ≤ n) :
    A b + a ≤ A a + b + B := by have := h.step a b ab bn;omega

lemma Reserve.last (h : P.Reserve F A B) (s : P.Suffix I y j q)
    (edge : G.Adj (P.v p) (P.v j)) (le : y ≤ p) (pn : p ≤ n) :
    A n ≤ startPos n q y A + (2*B+1) := by
  obtain ⟨r,⟨k,u,path⟩,_,t⟩ := h.near p n pn le_rfl
  have v := s.via s.mem s.start s.last edge.symm path (fun _ e => le.trans e.1)
  have w := h.growth le pn
  unfold startPos
  omega

lemma Reserve.between (h : P.Reserve F A B) (s : P.Suffix I y j q)
    {x y' j' q' p' : ℕ} {I' : Row} (s' : P.Suffix I' y' j' q')
    (edge : G.Adj (P.v p) (P.v j)) (edge' : G.Adj (P.v p') (P.v j'))
    (le : y ≤ p) (ord : p ≤ p') (bd : p' ≤ x) (xy : x ≤ y') :
    startPos n q' x A ≤ startPos n q y A + (3*B+2) := by
  have xn := xy.trans (s'.start.trans s'.last)
  obtain ⟨r,⟨k,u,path⟩,_,t⟩ := h.near p p' ord (bd.trans xn)
  have v := h.growth le (ord.trans (bd.trans xn))
  have w := h.growth bd xn
  obtain ⟨f,_,lf,sf⟩ := path
  obtain ⟨g,_,lg,sg⟩ := s'.path
  have c : q ≤ k+q'+2 := by
    refine s.shortest _ ⟨j,s.mem,(f.append (g.cons edge')).cons edge.symm,?_,?_⟩
    · rw [Walk.length_cons,Walk.length_append,Walk.length_cons,lf,lg]
      omega
    intro z hz
    rw [Walk.support_cons,List.mem_cons,Walk.mem_support_append_iff,Walk.support_cons,
      List.mem_cons] at hz
    rcases hz with rfl|hz|rfl|hz
    · exact ⟨j,s.last,s.start,rfl⟩
    · obtain ⟨i,l,m,e⟩ := sf _ hz
      exact ⟨i,l,le.trans m.1,e⟩
    · exact ⟨p',by omega,by omega,rfl⟩
    obtain ⟨i,l,m,e⟩ := sg _ hz
    exact ⟨i,l,by omega,e⟩
  have := s'.direct s'.mem s'.start s'.last
  have := s'.start
  unfold startPos
  omega

lemma one_parity {u v base limit : ℕ} {S E : Row} (low : base ≤ u)
    (upper : v ≤ base+limit+1+B) (hit : ∀ r ≤ limit, r%2=0 → r ∉ E → base+r ∈ S) :
    Budget.err S (Ico u v) ≤ #E+B := by
  let W := Ico (base+limit+1) v
  have l : #W ≤ B := by unfold W;rw [Nat.card_Ico];omega
  have sub : Budget.part (Ico u v \ S) (base%2) ⊆ Raise.slide base E ∪ W := by
    intro x hx
    obtain ⟨g,p⟩ := mem_filter.mp hx
    obtain ⟨z,m⟩ := mem_sdiff.mp g
    obtain ⟨xl,xv⟩ := mem_Ico.mp z
    by_cases e : x ≤ base+limit
    · apply mem_union_left
      rw [Raise.slide_iff]
      refine ⟨by omega,?_⟩
      by_contra h
      have g := hit (x-base) (by omega) (by omega) h
      rw [Nat.add_sub_of_le (by omega : base ≤ x)] at g
      exact m g
    exact mem_union_right _ (mem_Ico.mpr (by omega))
  have u' := (card_le_card sub).trans (card_union_le _ _)
  rw [Raise.slide_size] at u'
  have a : Budget.missing S (Ico u v) (base%2) ≤ #E+B := u'.trans (Nat.add_le_add_left l _)
  rcases (show base%2=0 ∨ base%2=1 by omega) with g|g <;> rw [g] at a
  · exact (min_le_left _ _).trans a
  exact (min_le_right _ _).trans a
end CycleLengths.Segment
