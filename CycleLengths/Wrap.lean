import CycleLengths.Duo
namespace CycleLengths.Segment
open SimpleGraph Finset Links
variable {V : Type*} {G : SimpleGraph V} {n i j k t z : ℕ} {P : Segment G n}
  {X : Duo n} {A B C D : ℕ → Prop} {p : Bool}

def Duo.route (X : Duo n) (A B : ℕ → Prop) (i : ℕ) :=
  (X.L.lo ≤ i ∧ i ≤ X.L.hi ∧ A (i-X.L.lo)) ∨
  (X.R.lo ≤ i ∧ i ≤ X.R.hi ∧ B (X.R.hi-i))

def Duo.tip (X : Duo n) (p : Bool) := if p then X.L.hi else X.R.lo

lemma Duo.outside (v : X.route A B i) : X.L.lo ≤ i ∧ i ≤ X.R.hi := by
  have := X.gap
  have := X.L.order
  have := X.R.order
  unfold route at v;omega

lemma Duo.separate (d : ∀ i, A i → C i → False) (e : ∀ i, B i → D i → False)
    (v : X.route A B i) (w : X.route C D i) : False := by
  have := X.gap
  rcases v with ⟨_,_,a⟩|⟨_,_,a⟩ <;> rcases w with ⟨_,_,b⟩|⟨_,_,b⟩
  · exact d _ a b
  · omega
  · omega
  exact e _ a b

lemma Duo.meet (v : X.route A B i) (u : X.L.hi ≤ i ∧ i ≤ X.R.lo) (p : Bool) :
    i=X.tip p ∨ i=X.tip (!p) := by
  unfold route at v
  cases p <;> simp [tip] <;> omega

lemma Piece.ends (w : P.Piece i j k A) (b : j ≤ n) : A j := by
  obtain ⟨q,_,_,v⟩ := w
  obtain ⟨i,hi,ai,e⟩ := v _ q.end_mem_support
  exact P.inj _ _ hi b e ▸ ai

lemma leg_piece {s : ℤ} (l : (P.tracks X).Leg (P.v i) (P.v j) s A B) :
    ∃ k : ℕ, (k:ℤ)=s ∧ P.Piece i j k (X.route A B) := by
  obtain ⟨q,hq,eq,f⟩ := l
  refine ⟨_,eq,q,hq,rfl,?_⟩
  intro x hx
  rcases f _ hx with ⟨v,h,w,e⟩|⟨v,h,w,e⟩
  · have m := coord_bounds X.L.order false h
    refine ⟨_,m.2.trans X.L.bound,.inl ⟨m.1,m.2,?_⟩,e⟩
    simp [coord,w]
  have m := coord_bounds X.R.order true h
  refine ⟨_,m.2.trans X.R.bound,.inr ⟨m.1,m.2,?_⟩,e⟩
  have : coord X.R.lo X.R.hi true v=X.R.hi-v := rfl
  rwa [this,show X.R.hi-(X.R.hi-v)=v by omega]

lemma cross_middle (d : ∀ i, A i → C i → False) (e : ∀ i, B i → D i → False)
    (l : P.Piece X.L.lo (X.tip p) k (X.route A B))
    (r : P.Piece X.R.hi (X.tip (!p)) t (X.route C D))
    (v : P.Piece X.L.hi X.R.lo z (fun i => X.L.hi ≤ i ∧ i ≤ X.R.lo)) :
    P.Piece X.L.lo X.R.hi (k+z+t) (fun i => X.L.lo ≤ i ∧ i ≤ X.R.hi) := by
  have ltip (q : Bool) : X.tip q ≤ n := by
    cases q
    · exact X.R.order.trans X.R.bound
    exact X.L.bound
  have m : P.Piece (X.tip p) (X.tip (!p)) z (fun i => X.L.hi ≤ i ∧ i ≤ X.R.lo) := by
    cases p
    · exact v.reverse
    exact v
  have a := l.ends (ltip p)
  have b := r.ends (ltip (!p))
  have sep := fun i => Duo.separate (X:=X) (i:=i) d e
  have left := l.join m (fun i h g =>
    (Duo.meet h g p).resolve_right fun eq => sep _ (eq ▸ h) b)
  have w := left.join r.reverse (by
    rintro i (h|h) g
    · exact False.elim (sep _ h g)
    exact (Duo.meet g h p).resolve_left fun eq => sep _ a (eq ▸ g))
  apply w.weaken
  rintro i ((h|h)|h)
  · exact Duo.outside h
  · exact ⟨X.L.order.trans h.1,h.2.trans X.R.order⟩
  exact Duo.outside h

lemma tracks_tip (P : Segment G n) (X : Duo n) (p : Bool) :
    (P.tracks X).port p (X.L.hi-X.L.lo) (X.R.hi-X.R.lo) = P.v (X.tip p) := by
  cases p
  · simp [Tracks.port,tracks,crop,coord,Duo.tip,show X.R.hi-(X.R.hi-X.R.lo)=X.R.lo from
      Nat.sub_sub_self X.R.order]
  simp [Tracks.port,tracks,cutPath,crop,coord,Duo.tip,Nat.add_sub_of_le X.L.order]

theorem wrap (hj : j ∈ P.dual X) (mid : P.Saving X.L.hi X.R.lo z) :
    P.Saving X.L.lo X.R.hi (z+j) := by
  obtain ⟨p,u,v,A,B,C,D,len,l,r,d,e,_,_⟩ := Tracks.cost_iff.mp hj
  have l0 : (P.tracks X).P.v 0=P.v X.L.lo := by simp [tracks,cutPath,crop,coord]
  have r0 : (P.tracks X).Q.v 0=P.v X.R.hi := by simp [tracks,crop,coord]
  rw [l0,tracks_tip] at l
  rw [r0,tracks_tip] at r
  obtain ⟨a,ha,left⟩ := leg_piece l
  obtain ⟨b,hb,right⟩ := leg_piece r
  obtain ⟨c,hc,w⟩ := mid
  have := X.L.order
  have := X.R.order
  exact ⟨_,by omega,cross_middle d e left right w⟩
end CycleLengths.Segment
