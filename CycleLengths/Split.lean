import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import CycleLengths.OneInterval
open Finset SimpleGraph
open scoped Pointwise
namespace CycleLengths.Segment
universe u
variable {V : Type u} {G : SimpleGraph V} {n t a b : ℕ}
noncomputable def vertices (P : Segment G n) := P.chords.biUnion ends
noncomputable def heads (P : Segment G a) (Q : Segment G b) : Finset ℕ := by
  classical
  exact (range (a+1)).filter (fun i => ∃ j ≤ b, G.Adj (P.v i) (Q.v j))

noncomputable def joined (P : Segment G a) (Q : Segment G b) : Finset ℕ := by
  classical
  exact (range (a+b+2)).filter fun k =>
    ∃ w : G.Walk (P.v 0) (Q.v 0), w.IsPath ∧ w.length=k ∧
      ∀ x ∈ w.support, (∃ i ≤ a, P.v i = x) ∨ (∃ j ≤ b, Q.v j = x)

def LinkBound (L : ℕ) : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} {a b : ℕ} (P : Segment G a) (Q : Segment G b),
    (∀ i ≤ a, ∀ j ≤ b, P.v i ≠ Q.v j) → #(P.heads Q) ≤ L * #(P.joined Q)

def Lemma2_1 : Prop := ∃ L : ℕ, 1 ≤ L ∧ LinkBound.{u} L
def Lemma2_2 : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ ∀ {V : Type u} {G : SimpleGraph V} {n : ℕ} (P : Segment G n),
    covered P.chords ≤ D * (#P.savings-1)

variable (P : Segment G n)
lemma vertex_iff {x : ℕ} : x ∈ P.vertices ↔ x ≤ n ∧ ∃ y ≤ n,
    (x+1 < y ∨ y+1 < x) ∧ G.Adj (P.v x) (P.v y) := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,e,hx⟩ := mem_biUnion.mp h
    obtain ⟨l,r,g⟩ := valid _ e
    change a+1<b at l
    change b≤n at r
    change G.Adj (P.v a) (P.v b) at g
    simp only [ends,mem_insert,mem_singleton,left,right] at hx
    rcases hx with rfl|rfl
    · exact ⟨by omega,b,r,.inl l,g⟩
    exact ⟨r,a,by omega,.inr l,g.symm⟩
  rintro ⟨hx,y,hy,h,e⟩
  rcases h with l|l
  · exact mem_biUnion.mpr ⟨(x,y),mem_chords.mpr ⟨l,hy,e⟩,by simp [ends,left]⟩
  exact mem_biUnion.mpr ⟨(y,x),mem_chords.mpr ⟨l,hx,e.symm⟩,by simp [ends,right]⟩

def front (h : t<n) : Segment G t where
  v := P.v
  inj := fun i j l r => P.inj i j (by omega) (by omega)
  edge := fun i hi => P.edge i (by omega)

def back (h : t<n) : Segment G (n-t-1) where
  v := fun i => P.v (n-i)
  inj := by
    intro i j l r e
    have := P.inj _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) e
    omega
  edge := by
    intro i hi
    have f := (P.edge (n-(i+1)) (by omega)).symm
    rwa [show n-(i+1)+1=n-i by omega] at f

lemma separated (h : t<n) : ∀ i ≤ t, ∀ j ≤ n-t-1, (P.front h).v i ≠ (P.back h).v j := by
  intro i hi j hj e
  have := P.inj i (n-j) (by omega) (by omega) e
  omega

lemma joined_reverse {a b : ℕ} (A : Segment G a) (B : Segment G b) :
    B.joined A ⊆ A.joined B := by
  classical
  intro k hk
  unfold joined at *
  obtain ⟨u,w,e,l,g⟩ := mem_filter.mp hk
  rw [mem_range] at u
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),w.reverse,e.reverse,by rw [Walk.length_reverse,l],?_⟩
  intro x hx
  exact (g x (by simpa using hx)).symm

lemma joined_size (h : t<n) : #((P.front h).joined (P.back h)) ≤ #P.savings := by
  classical
  have lens (k) (hk : k ∈ (P.front h).joined (P.back h)) :
      k ≤ n ∧ n-k ∈ P.savings := by
    unfold joined at hk
    obtain ⟨u,w,e,l,g⟩ := mem_filter.mp hk
    rw [mem_range] at u
    simp only [front,back,Nat.sub_zero] at w e l g
    have piece : P.Piece 0 n k (fun _ => True) := by
      refine ⟨w,e,l,?_⟩
      intro x hx
      rcases g x hx with ⟨i,hi,eq⟩|⟨i,hi,eq⟩
      · exact ⟨i,by omega,trivial,eq⟩
      exact ⟨n-i,Nat.sub_le _ _,trivial,eq⟩
    exact ⟨by omega,piece.save (by omega)⟩
  refine card_le_card_of_injOn (fun k => n-k) (fun k hk => (lens k hk).2) ?_
  intro i hi j hj e
  have := (lens i hi).1
  have := (lens j hj).1
  dsimp at e
  omega

lemma sum_subset (h : t<n) : (P.front h).savings + (P.back h).savings ⊆ P.savings := by
  classical
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  unfold savings at ha hb
  obtain ⟨_,k,hk,w,e,l,s⟩ := mem_filter.mp ha
  obtain ⟨_,m,hm,v,f,g,r⟩ := mem_filter.mp hb
  have u : P.Piece 0 t k (fun i => i≤t) := by
    refine ⟨w,e,l,?_⟩
    intro x hx
    obtain ⟨i,hi,_,q⟩ := s x hx
    exact ⟨i,by omega,hi,q⟩
  have d : P.Piece n (n-(n-t-1)) m (fun i => t<i) := by
    refine ⟨v,f,g,?_⟩
    intro x hx
    obtain ⟨i,hi,_,q⟩ := r x hx
    exact ⟨n-i,by omega,by omega,q⟩
  rw [show n-(n-t-1) = t+1 by omega] at d
  exact (u.link (P.edge t h) d.reverse (by intros;omega)).save (by omega)

lemma balanced (S : Finset ℕ) (h : ∀ x ∈ S, x ≤ n) (hk : 2 ≤ #S) :
    ∃ t < n, #S ≤ 2 * #(S.filter (· ≤ t)) + 1 ∧ #S ≤ 2 * #(S.filter (t < ·)) + 1 := by
  classical
  let F := fun k => S.filter (· ≤ k)
  have top : F n = S := filter_eq_self.mpr h
  let U := (range (n+1)).filter fun i => #S ≤ 2 * #(F i) + 1
  obtain ⟨i,hi,lo⟩ := exists_min_image U id
    ⟨n,mem_filter.mpr ⟨by simp,by rw [top];omega⟩⟩
  obtain ⟨hi,hf⟩ := mem_filter.mp hi
  rw [mem_range] at hi
  have up : 2 * #(F i) ≤ #S+1 := by
    by_cases e : i=0
    · have z : F i ⊆ {0} := fun j hj => mem_singleton.mpr (by have := (mem_filter.mp hj).2;omega)
      have := card_le_card z
      rw [card_singleton] at this
      omega
    have low : 2 * #(F (i-1))+1 < #S := by
      by_contra! neg
      have t : i ≤ i-1 := lo _ (mem_filter.mpr ⟨mem_range.mpr (by omega),neg⟩)
      omega
    have sub : F i ⊆ insert i (F (i-1)) := by
      intro j hj
      obtain ⟨g,v⟩ := mem_filter.mp hj
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne => mem_filter.mpr ⟨g,by omega⟩)
    have := (card_le_card sub).trans (card_insert_le _ _)
    omega
  have strict : i < n := by
    by_contra! bad
    rw [show i=n by omega,top] at up
    omega
  have eq : S.filter (i < ·) = S \ F i := by ext x; by_cases g : x ∈ S <;> simp [F,g]
  refine ⟨i,strict,hf,?_⟩
  rw [eq,card_sdiff (show F i ⊆ S from filter_subset _ _)]
  omega

theorem split_bound {L : ℕ} (links : LinkBound.{u} L) (pos : 0 < #P.vertices) :
    ∃ t : ℕ, ∃ h : t<n,
      #P.vertices ≤ 2*(#(P.front h).vertices+L*#P.savings)+1 ∧
      #P.vertices ≤ 2*(#(P.back h).vertices+L*#P.savings)+1 := by
  classical
  have two : 2 ≤ #P.vertices := by
    obtain ⟨x,hx⟩ := card_pos.mp pos
    obtain ⟨u,y,w,q,g⟩ := (P.vertex_iff.mp hx)
    have hy := P.vertex_iff.mpr ⟨w,x,u,q.symm,g.symm⟩
    have sub : ({x,y} : Finset ℕ) ⊆ P.vertices := insert_subset hx (singleton_subset_iff.mpr hy)
    have le := card_le_card sub
    rwa [card_pair (by omega : x≠y)] at le
  obtain ⟨t,h,p,q⟩ := balanced P.vertices (fun i hi => (P.vertex_iff.mp hi).1) two
  let A := P.front h
  let B := P.back h
  have u : P.vertices.filter (· ≤ t) ⊆ A.vertices ∪ A.heads B := by
    intro x hx
    obtain ⟨hx,l⟩ := mem_filter.mp hx
    obtain ⟨_,y,g,e,ad⟩ := P.vertex_iff.mp hx
    by_cases b : y≤t
    · exact mem_union_left _ (A.vertex_iff.mpr ⟨l,y,b,e,ad⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),n-y,by omega,?_⟩)
    change G.Adj (P.v x) (P.v (n-(n-y)))
    rwa [Nat.sub_sub_self g]
  have v : #(P.vertices.filter (t < ·)) ≤ #(B.vertices ∪ B.heads A) := by
    apply card_le_card_of_injOn (fun x => n-x)
    · intro x hx
      obtain ⟨hx,l⟩ := mem_filter.mp hx
      obtain ⟨r,y,g,e,ad⟩ := P.vertex_iff.mp hx
      have ad' : G.Adj (B.v (n-x)) (P.v y) := by
        change G.Adj (P.v (n-(n-x))) (P.v y)
        rwa [Nat.sub_sub_self r]
      by_cases b : y≤t
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),y,b,ad'⟩)
      refine mem_union_left _ (B.vertex_iff.mpr ⟨by omega,n-y,by omega,by omega,?_⟩)
      change G.Adj _ (P.v (n-(n-y)))
      rwa [Nat.sub_sub_self g]
    intro x hx y hy eq
    have := (P.vertex_iff.mp (mem_filter.mp hx).1).1
    have := (P.vertex_iff.mp (mem_filter.mp hy).1).1
    dsimp at eq
    omega
  have av := (card_le_card u).trans (card_union_le _ _)
  have bv := v.trans (card_union_le _ _)
  have ax : #(A.heads B) ≤ L*#P.savings :=
    (links A B (P.separated h)).trans (Nat.mul_le_mul_left _ (P.joined_size h))
  have bx : #(B.heads A) ≤ L*#P.savings :=
    (links B A (fun i hi j hj => (P.separated h j hj i hi).symm)).trans
      (Nat.mul_le_mul_left _ ((card_le_card (joined_reverse A B)).trans (P.joined_size h)))
  exact ⟨t,h,by change _ ≤ 2*(#A.vertices+_)+1;omega,
    by change _ ≤ 2*(#B.vertices+_)+1;omega⟩
end CycleLengths.Segment
