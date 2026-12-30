import CycleLengths.Partition
namespace CycleLengths.Segment
universe u
open Finset Mesh SimpleGraph
variable {V : Type u} {G : SimpleGraph V} {n h m l j g b d t D : ℕ} {P : Segment G n}
  {C U K : Row} {E H : ℕ → Row}

def countError (n h j l g b D t d : ℕ) :=
  j*(h/b)+10*slack (b*D) h+pairError l g b h+t*(16+2*h)+2*((n+1)/d+t*(slack (b*D) h+1))

def Credits (P : Segment G n) (C : Row) (E : ℕ → Row) (t d : ℕ) :=
  ∀ A B, P.Reserve (C.biUnion E) A B →
  ∃ F, Budget.Family F (Ico (A n) n) ∧ #F ≤ t ∧
    #(C.biUnion E) ≤ Budget.total P.savings F+(n+1)/d+t*(B+1)

def Linear (P : Segment G n) (D : ℕ) :=
  ∀ i : Slice n, covered (P.cutPath i).chords ≤ D*#(P.localSet i)

theorem Ready.count (p : P.Ready K h j l g) (dis : Disjoint K (C.biUnion E))
    (lin : P.Linear D) (cred : P.Credits C E t d) (dp : 0<D) (bp : 0<b) (hp : 0<h) :
    let e := countError n h j l g b D t d
    #K+2*#(C.biUnion E) ≤ 6*#P.savings+e ∧ #K ≤ 5*#P.savings+nu P.chords+e := by
  obtain ⟨I,x,c,s,w,act⟩ := p
  obtain ⟨A,a,f,Z,r⟩ := s.process dis bp dp (fun i _ => lin i)
  have g := act f ⟨s.sep,r.localSave⟩ _ bp hp
  obtain ⟨F,v,size,z⟩ := cred _ _ r.reserve
  obtain ⟨u₁,u₂⟩ := r.budget s g v
  have := Nat.mul_le_mul_right (16+2*h) size
  rw [singleError,c] at u₁ u₂
  dsimp only [countError];omega

theorem count_finite (m d : ℕ) (dp : 0<d) :
    ∃ D t N : ℕ, 0<D ∧ ∀ n h j l g b, N ≤ n+1 → 0<b → 0<h →
    ∀ {V : Type u} {G : SimpleGraph V} (P : Segment G n) (K C U : Row) (E H : ℕ → Row),
    P.Partition K h j l g → P.Earlier C E → P.flip.Earlier U H →
    #C ≤ m → #U ≤ m → Disjoint K (C.biUnion E) → Disjoint (reflect n K) (U.biUnion H) →
    let e := countError n h j l g b D t d
    #K+2*max #(C.biUnion E) #(U.biUnion H) ≤ 6*#P.savings+e ∧
      #K ≤ 5*#P.savings+nu P.chords+e := by
  obtain ⟨D,pos,lin⟩ := CycleLengths.lemma2_2.{u}
  obtain ⟨t,N,rule⟩ := marked_credit.{u} m d dp
  refine ⟨D,t,N,pos,?_⟩
  intro n h j l g b large bp hp V G P K C U E H q r v c z dis sep
  have lp (Q : Segment G n) : Q.Linear D := fun i => (lin (Q.cutPath i)).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have a := q.ready.count dis (lp P) (fun A B e => rule _ large _ _ _ A B r c e) pos bp hp
  have w := (q.reflected.count sep (lp P.flip)
    (fun A B e => rule _ large _ _ _ A B v z e) pos bp hp).1
  rw [reflect_card q.1,← P.opposite_flip.savings_eq] at w
  exact ⟨by have := a.1;omega,a.2⟩
end CycleLengths.Segment
