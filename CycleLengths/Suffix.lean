import CycleLengths.Detours
namespace CycleLengths.Segment
open SimpleGraph Finset Mesh
variable {V : Type*} {G : SimpleGraph V} {n a b c y q j k : ℕ} {P : Segment G n}
  {I : Row} {R : ℕ → Prop}

def TailWalk (P : Segment G n) (I : Row) (y q : ℕ) :=
  ∃ j ∈ I, ∃ p : G.Walk (P.v j) (P.v n), p.length=q ∧
    ∀ x ∈ p.support, ∃ i ≤ n, y ≤ i ∧ P.v i=x

structure Suffix (P : Segment G n) (I : Row) (y j q : ℕ) : Prop where
  mem : j ∈ I
  start : y ≤ j
  last : j ≤ n
  path : P.Piece j n q (fun i => y ≤ i ∧ (i ∈ I → i=j))
  shortest : ∀ k, P.TailWalk I y k → q ≤ k

lemma shortest (P : Segment G n) (ne : I.Nonempty) (onwards : ∀ i ∈ I, y ≤ i ∧ i ≤ n) :
    ∃ j q, P.Suffix I y j q := by
  classical
  have ex : ∃ k, P.TailWalk I y k := by
    obtain ⟨i,hi⟩ := ne
    obtain ⟨l,u⟩ := onwards i hi
    obtain ⟨w,_,_,s⟩ := P.straight u le_rfl
    refine ⟨w.length,i,hi,w,rfl,?_⟩
    intro x hx
    obtain ⟨t,tn,h,e⟩ := s x hx
    exact ⟨t,tn,l.trans h.1,e⟩
  obtain ⟨j,hj,p,h,s⟩ := Nat.find_spec ex
  obtain ⟨l,u⟩ := onwards j hj
  have least (k) (w : P.TailWalk I y k) : p.length ≤ k := h.le.trans (Nat.find_min' ex w)
  have path : p.IsPath := by
    apply p.bypass_eq_self_of_length_le (least _ ⟨j,hj,p.bypass,rfl,
      fun x hx => s x (p.support_bypass_subset hx)⟩) ▸ p.bypass_isPath
  refine ⟨j,p.length,hj,l,u,⟨p,path,rfl,?_⟩,least⟩
  intro x hx
  obtain ⟨i,il,iy,ei⟩ := s x hx
  refine ⟨i,il,⟨iy,?_⟩,ei⟩
  intro hi
  have v : P.v i ∈ p.support := by rwa [ei]
  have le := least _ ⟨i,hi,p.dropUntil _ v,rfl,fun z hz => s z (p.support_dropUntil_subset v hz)⟩
  have eq := congrArg Walk.length (p.take_spec v)
  rw [Walk.length_append] at eq
  have z : (p.takeUntil _ v).length=0 := by omega
  have e : P.v j=P.v i := by
    have g := (p.takeUntil _ v).getVert_length
    rwa [z,Walk.getVert_zero] at g
  exact P.inj _ _ il u e.symm

lemma Suffix.direct (s : P.Suffix I y j q) {i} (h : i ∈ I) (l : y ≤ i) (u : i ≤ n) :
    q+i ≤ n := by
  obtain ⟨w,_,len,sup⟩ := P.straight u le_rfl
  have v : q ≤ n-i := s.shortest _ ⟨i,h,w,len,by
    intro x hx
    obtain ⟨t,tn,m,e⟩ := sup x hx
    exact ⟨t,tn,l.trans m.1,e⟩⟩
  omega

lemma Suffix.via (s : P.Suffix I y j q) {i} (h : i ∈ I) (l : y ≤ i) (u : i ≤ n)
    (edge : G.Adj (P.v i) (P.v a)) (pa : P.Piece a n k R) (zone : ∀ x, R x → y ≤ x) :
    q ≤ k+1 := by
  obtain ⟨w,_,len,sup⟩ := pa
  refine s.shortest _ ⟨i,h,w.cons edge,by rw [Walk.length_cons,len],?_⟩
  intro x hx
  rw [Walk.support_cons,List.mem_cons] at hx
  rcases hx with rfl|hx
  · exact ⟨i,u,l,rfl⟩
  obtain ⟨t,tn,m,e⟩ := sup x hx
  exact ⟨t,tn,zone _ m,e⟩
end CycleLengths.Segment
