import CycleLengths.Segments
namespace CycleLengths.Segment
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V} {n a b c k m : ℕ} {P : Segment G n}
  {R T : ℕ → Prop}

lemma Piece.weaken (p : P.Piece a b k R) (h : ∀ i, R i → T i) : P.Piece a b k T := by
  obtain ⟨w,u,v,t⟩ := p
  refine ⟨w,u,v,?_⟩
  intro x hx
  obtain ⟨i,l,g,r⟩ := t x hx
  exact ⟨i,l,h i g,r⟩

lemma Piece.join (p : P.Piece a b k R) (q : P.Piece b c m T)
    (meet : ∀ i, R i → T i → i=b) : P.Piece a c (k+m) (fun i => R i ∨ T i) := by
  obtain ⟨f,hf,lf,sf⟩ := p
  obtain ⟨g,hg,lg,sg⟩ := q
  refine ⟨f.append g,?_,by rw [Walk.length_append,lf,lg],?_⟩
  · rw [Walk.isPath_def,Walk.support_append,List.nodup_append]
    have h := hg.support_nodup
    rw [g.support_eq_cons,List.nodup_cons] at h
    refine ⟨hf.support_nodup,h.2,List.disjoint_left.mpr ?_⟩
    intro x hx hy
    obtain ⟨i,hi,ri,vi⟩ := sf x hx
    obtain ⟨j,hj,tj,vj⟩ := sg x ((g.mem_support_iff).mpr (.inr hy))
    have := P.inj _ _ hi hj (vi.trans vj.symm)
    subst j
    rw [← vi,meet i ri tj] at hy
    exact h.1 hy
  intro x hx
  rcases (Walk.mem_support_append_iff _ _).mp hx with u|u
  · obtain ⟨i,l,r,v⟩ := sf x u
    exact ⟨i,l,.inl r,v⟩
  obtain ⟨i,l,r,v⟩ := sg x u
  exact ⟨i,l,.inr r,v⟩

lemma point (P : Segment G n) (l : a ≤ n) : P.Piece a a 0 (·=a) :=
  ⟨.nil,.nil,rfl,fun _ h => ⟨_,l,rfl,(Walk.mem_support_nil_iff.mp h).symm⟩⟩

def Saving (P : Segment G n) (a b s : ℕ) :=
  ∃ k, a+k+s=b ∧ P.Piece a b k (fun i => a ≤ i ∧ i ≤ b)

lemma Saving.zero (P : Segment G n) (le : a ≤ b) (l : b ≤ n) : P.Saving a b 0 :=
  ⟨_,by rw [Nat.add_zero,Nat.add_sub_of_le le],P.straight le l⟩

lemma Saving.bound {s} (p : P.Saving a b s) : a+s ≤ b := by
  obtain ⟨k,h,_⟩ := p
  omega

lemma Saving.join {s t} (p : P.Saving a b s) (q : P.Saving b c t) : P.Saving a c (s+t) := by
  obtain ⟨k,lk,p⟩ := p
  obtain ⟨m,lm,q⟩ := q
  exact ⟨k+m,by omega,(p.join q (by intros;omega)).weaken (by intros;omega)⟩

lemma Saving.extend {s x y} (p : P.Saving a b s) (left : x ≤ a) (right : b ≤ y) (yn : y ≤ n) :
    P.Saving x y s := by
  have ab := p.bound
  simpa using (((Saving.zero P left (by omega)).join p).join (Saving.zero P right yn))

lemma Saving.full {s} (p : P.Saving 0 n s) : s ∈ P.savings := by
  obtain ⟨k,e,q⟩ := p
  exact q.save (by omega)
end CycleLengths.Segment
