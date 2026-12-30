import CycleLengths.CellTotals

namespace CycleLengths.Segment
open SimpleGraph Finset Mesh Raise
variable {V : Type*} {G : SimpleGraph V} {n j y q B x l N k m M D L e K h : ℕ}
  {P : Segment G n} {I F J J' R R' : Row} {A : ℕ → ℕ} {E : ℕ → Row} {β : ℚ}

/-- Two leaves near the ends allow comparison of consecutive savings intervals. -/
def Anchor (P : Segment G n) (J : Row) (A : ℕ → ℕ) (B : ℕ) (R : Row) :=
  R = ∅ ∨ ∃ (I : Row) (y j q x u v : ℕ), P.Suffix I y j q ∧
    leftEnd J ≤ u ∧ u ≤ x ∧ x ≤ y ∧ y ≤ v ∧ v ≤ leftEnd J+#J ∧ v ≤ n ∧
    G.Adj (P.v u) (P.v j) ∧ G.Adj (P.v v) (P.v j) ∧ R = band n q B x y A

lemma Anchor.sub (r : P.Reserve F A B) (a : P.Anchor J A B R) :
    R ⊆ Ico (A n) n := by
  rcases a with e|⟨I,y,j,q,x,u,v,s,_,_,xy,yv,_,vn,_,edge,eq⟩
  · rw [e];exact empty_subset _
  have l := r.last s edge yv vn
  have b := r.bound x (by omega)
  rw [eq,band]
  apply Ico_subset_Ico (by omega)
  unfold startPos
  omega

lemma Anchor.dis (r : P.Reserve F A B)
    (a : P.Anchor J A B R) (b : P.Anchor J' A B R') (ord : leftEnd J+#J ≤ leftEnd J') :
    Disjoint R R' := by
  rcases a with e|⟨I,y,j,q,x,u,v,s,_,_,xy,yv,l,_,_,edge,eq⟩
  · simp [e]
  rcases b with e|⟨I',y',j',q',x',u',v',s',p,w,t,_,_,_,edge',_,eq'⟩
  · simp [e]
  have g := r.between s s' edge edge' yv (by omega) w t
  rw [eq,eq',band,band,disjoint_left]
  intro i hi hi'
  have := mem_Ico.mp hi
  have := mem_Ico.mp hi'
  omega

lemma anchors {U : Finset Row} {R : Row → Row} (r : P.Reserve F A B)
    (dis : (U : Set Row).PairwiseDisjoint id) (int : ∀ J ∈ U, Interval J)
    (pos : ∀ J ∈ U, 0<#J) (a : ∀ J ∈ U, P.Anchor J A B (R J)) :
    (U : Set Row).PairwiseDisjoint R := by
  intro J hj J' hj' v
  rcases before (int _ hj) (int _ hj') (dis hj hj' v) (pos _ hj) (pos _ hj') with g|g
  · exact Anchor.dis r (a _ hj) (a _ hj') g
  exact (Anchor.dis r (a _ hj') (a _ hj) g).symm

lemma MarkedCell.anchor (c : P.MarkedCell k m M D L e K β (leftEnd J) #J J I E)
    (s : P.Suffix I y j q)
    (hx : x=leftEnd J+inset #J k) (hy : y=leftEnd J+#J-inset #J k)
    (A : ℕ → ℕ) (B : ℕ) : P.Anchor J A B (Segment.band n q B x y A) := by
  have w := (c.param.width c.big).2.2.2
  obtain ⟨u,hu,uu⟩ := c.hit s.mem (le_refl _) (by omega)
  obtain ⟨v,hv,vv⟩ := c.hit (a:=y) s.mem (by omega) (by omega)
  have := c.late _ s.mem
  rw [mem_Ico] at hu hv
  exact Or.inr ⟨I,y,j,q,x,u,v,s,by omega,by omega,by omega,by omega,by omega,
    by omega,c.edge _ s.mem _ uu,c.edge _ s.mem _ vv,rfl⟩
end CycleLengths.Segment
