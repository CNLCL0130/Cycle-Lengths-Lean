import CycleLengths.Linear
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
open scoped Pointwise
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {C : Tracks G a b}

def Twin (C : Tracks G a b) (x y v w : V) (k : ℤ) (I J : ℕ → Prop) :=
  ∃ (l t : ℤ) (A B D E : ℕ → Prop), l+t=k ∧ C.Leg x v l A B ∧ C.Leg y w t D E ∧
    (∀ i, A i → D i → False) ∧ (∀ i, B i → E i → False) ∧
    (∀ i, A i ∨ D i → I i) ∧ (∀ i, B i ∨ E i → J i)

def Pair (C : Tracks G a b) (i j r s : ℕ) (k : ℤ) :=
  ∃ p, C.Twin (C.P.v i) (C.Q.v j) (C.port p r s) (C.port (!p) r s) k (span i r) (span j s)

def Double (C : Tracks G a b) (S : Row) (f : ℕ → ℕ) (z : ℤ) :=
  ∀ i j r s, i ≤ r → r ≤ a → j ≤ s → s ≤ b → Inside S f i j (r+1) (s+1) →
    C.Pair i j r s ((r:ℤ)-i+s-j-z)

noncomputable def costs (C : Tracks G a b) : Row := by
  classical
  exact (range (a+b+1)).filter fun t => C.Pair 0 0 a b ((a:ℤ)+b-t)

variable {x y v w m n u o : V} {k t : ℤ} {I J R T : ℕ → Prop}
    {S U : Row} {f : ℕ → ℕ} {i j r s : ℕ}

lemma Twin.exchange (h : C.Twin x y v w k I J) : C.Twin y x w v k I J := by
  obtain ⟨l,t,A,B,D,E,e,p,q,d,g,h₁,h₂⟩ := h
  exact ⟨t,l,D,E,A,B,by omega,q,p,fun a b c => d a c b,fun a b c => g a c b,
    fun a b => h₁ _ b.symm,fun a b => h₂ _ b.symm⟩

lemma Twin.swapAxes (h : C.Twin x y v w k I J) :
    (show Tracks G b a from ⟨C.Q,C.P,fun _ l _ r => (C.sep _ r _ l).symm⟩).Twin x y v w k J I := by
  obtain ⟨l,t,A,B,D,E,e,⟨p,hp,ep,sp⟩,⟨q,hq,eq,sq⟩,d,g,h₁,h₂⟩ := h
  exact ⟨l,t,B,A,E,D,e,⟨p,hp,ep,fun _ he => (sp _ he).symm⟩,
    ⟨q,hq,eq,fun _ he => (sq _ he).symm⟩,g,d,h₂,h₁⟩

lemma Twin.link (h : C.Twin x y v w k I J) (e : G.Adj v m) (g : G.Adj w n)
    (a : C.Twin m n u o t R T) (d : ∀ i, I i → R i → False)
    (b : ∀ i, J i → T i → False) {X Y : ℕ → Prop}
    (z : ∀ i, I i ∨ R i → X i) (l : ∀ i, J i ∨ T i → Y i) :
    C.Twin x y u o (k+t+2) X Y := by
  obtain ⟨k₁,k₂,A,B,D,E,c,p,q,ad,be,ij,jj⟩ := h
  obtain ⟨t₁,t₂,F,H,K,L,m,r,s,fk,hl,rr,tt⟩ := a
  have f1 := p.link e r (fun i a f => d i (ij i (.inl a)) (rr i (.inl f)))
    (fun i a f => b i (jj i (.inl a)) (tt i (.inl f)))
  have f2 := q.link g s (fun i a f => d i (ij i (.inr a)) (rr i (.inr f)))
    (fun i a f => b i (jj i (.inr a)) (tt i (.inr f)))
  refine ⟨_,_,_,_,_,_,by exact show k₁+1+t₁+(k₂+1+t₂)=k+t+2 by omega,f1,f2,?_,?_,?_,?_⟩
  · rintro i (a|f) (c|k)
    · exact ad i a c
    · exact d i (ij i (.inl a)) (rr i (.inr k))
    · exact d i (ij i (.inr c)) (rr i (.inl f))
    exact fk i f k
  · rintro i (a|f) (c|k)
    · exact be i a c
    · exact b i (jj i (.inl a)) (tt i (.inr k))
    · exact b i (jj i (.inr c)) (tt i (.inl f))
    exact hl i f k
  · rintro i ((h|h)|(h|h))
    · exact z _ (.inl (ij _ (.inl h)))
    · exact z _ (.inr (rr _ (.inl h)))
    · exact z _ (.inl (ij _ (.inr h)))
    exact z _ (.inr (rr _ (.inr h)))
  rintro i ((h|h)|(h|h))
  · exact l _ (.inl (jj _ (.inl h)))
  · exact l _ (.inr (tt _ (.inl h)))
  · exact l _ (.inl (jj _ (.inr h)))
  exact l _ (.inr (tt _ (.inr h)))

lemma Pair.append {d e : ℕ} (p : C.Pair i j (d-1) (e-1) k)
    (q : C.Pair d e r s t) (id : i<d) (dr : d ≤ r) (ra : r ≤ a)
    (je : j<e) (es : e ≤ s) (sb : s ≤ b) : C.Pair i j r s (k+t+2) := by
  have g := C.P.edge (d-1) (by omega)
  have h := C.Q.edge (e-1) (by omega)
  rw [show d-1+1=d by omega] at g
  rw [show e-1+1=e by omega] at h
  obtain ⟨x,f⟩ := p
  obtain ⟨y,l⟩ := q
  cases x
  · refine ⟨!y,?_⟩
    rw [Bool.not_not]
    exact f.link h g l.exchange (by simp only [span];intros;omega)
      (by simp only [span];intros;omega) (by simp only [span];intros;omega)
      (by simp only [span];intros;omega)
  exact ⟨y,f.link g h l (by simp only [span];intros;omega)
    (by simp only [span];intros;omega) (by simp only [span];intros;omega)
    (by simp only [span];intros;omega)⟩

lemma Double.add (p : C.Double S f k) (q : C.Double U f t) (ns : S.Nonempty)
    (nu : U.Nonempty) (d : Before f S U) : C.Double (S ∪ U) f (k+t) := by
  intro i j r s _ ra _ sb bnd
  obtain ⟨x,y,_,xr,_,ys,l,h⟩ := split_box bnd nu d
  obtain ⟨z,hz⟩ := ns
  obtain ⟨i1,i2,j1,j2⟩ := l _ hz
  have e : Inside S f i j (x-1+1) (y-1+1) := by
    rwa [show x-1+1=x by omega,show y-1+1=y by omega]
  have a := p i j (x-1) (y-1) (by omega) (by omega) (by omega) (by omega) e
  have b := q x y r s (by omega) ra (by omega) sb h
  convert a.append b (by omega) (by omega) ra (by omega) (by omega) sb using 1
  omega

lemma zero_double : C.Double S f 0 := by
  intro i j r s ir ra js sb _
  exact ⟨true,_,_,_,_,_,_,show (r:ℤ)-i+((s:ℤ)-j)=(r:ℤ)-i+s-j-0 by omega,
    C.first ir ra,C.second js sb,(by intros;contradiction),(by intros;contradiction),
    (by simp [void]),(by simp [void])⟩

lemma Pair.nonneg (p : C.Pair i j r s k) : 0 ≤ k := by
  obtain ⟨_,_,_,_,_,_,_,eq,⟨u,_,h,_⟩,⟨v,_,l,_⟩,_⟩ := p
  omega

lemma cost_iff {n : ℕ} : n ∈ C.costs ↔ C.Pair 0 0 a b ((a:ℤ)+b-n) := by
  classical
  unfold costs
  rw [mem_filter]
  exact and_iff_right_of_imp (fun h => mem_range.mpr (by have := h.nonneg;omega))

lemma zero_cost : 0 ∈ C.costs := by
  rw [cost_iff]
  simpa using (zero_double (C:=C) (S:=∅) (f:=id) 0 0 a b (Nat.zero_le _) le_rfl
    (Nat.zero_le _) le_rfl (by intro x hx; simp at hx))
end CycleLengths.Links.Tracks
