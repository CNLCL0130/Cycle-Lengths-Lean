import CycleLengths.OrderedCore
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}


lemma Pattern4.adjacent (pat : Pattern4 (UsesArrow T f) p q a x y d e k g h)
    (v : Licensed L U T f H) :
    ∃ F ⊆ H, #F ≤ 4 ∧ ∀ (n) E, F ⊆ E →
      Fixed (basePath n E) p q (entry L a) (entry L d) (entry L e) (entry L k) (entry L g) (entry L h) ∧
      (chordGraph E).Adj (entry L x) (middleY p q (entry L e) (entry L k)) ∧
      (chordGraph E).Adj (entry L y) (middleZ p q (entry L g) (entry L h)) := by
  have w := pat.map (ρ:=entry L) (S:=(chordGraph H).Adj) (fun _ _ m =>
    ⟨(v _ _ m).2.2.1,.inr (v _ _ m).2.2.2⟩)
  have z : Fixed (basePath 0 H) p q (entry L a) (entry L d)
      (entry L e) (entry L k) (entry L g) (entry L h) := w.1
  obtain ⟨S,s,t,r⟩ := z.extract
  obtain ⟨Y,l,m,g⟩ := pair_extract w.2.1 w.2.2
  exact ⟨S ∪ Y,union_subset s l,(card_union_le _ _).trans (by omega),
    fun _ _ i => ⟨r _ (Subset.trans subset_union_left i),g _ (Subset.trans subset_union_right i)⟩⟩

lemma replay_decomp (l : L.Nodup) (e₀ : L=parts A I B J C K D)
    (v : Faces (ports phase a d e k g h) A B C D)
    (o : Exposed U (ports phase a d e k g h) I J K)
    (t : W ⊆ I++J++K) (eq : (I++J++K).toFinset \ W.toFinset=X)
    (use : ∀ {n E}, F ⊆ E → Reroute (basePath n E) L →
      Fixed (basePath n E) p q a d e k g h ∧ UsePass (basePath n E) p q e k g h (I++J++K) W) :
    Replay L (twist phase p q A B C D W) U X F := by
  subst X L
  exact replay_four l v o t use

lemma realize_four (l : L.Nodup) (cl : ClearCuts L U M) (v : Licensed L U T f H)
    (o : Eight 0 a x y d e k g h) (dn : d<L.length) (kn : k<L.length) (hn : h<L.length)
    (p₁ : Disjoint (Icc a d) M) (p₂ : Disjoint (Icc e k) M) (p₃ : Disjoint (Icc g h) M)
    (pat : Pattern4 (UsesArrow T f) p q a x y d e k g h) :
    Realized L U (cutFour a x y d e k g h) H := by
  obtain ⟨r,t⟩ := o.inline l dn kn hn
  obtain ⟨A,B,C,D,eq,w⟩ := t.decompose
  obtain ⟨sub,diff⟩ := o.gaps l dn kn hn r
  obtain ⟨F,u,b,adj⟩ := pat.adjacent v
  have ex := o.opened l dn kn hn cl v p₁ p₂ p₃ pat r
  obtain ⟨_,_,m⟩ := o.onX
  have lx : x<L.length := by omega
  have ly : y<L.length := by omega
  refine ⟨_,u,b,_,replay_decomp (p:=p) (q:=q) (phase:=r) (a:=entry L a) (d:=entry L d)
    (e:=entry L e) (k:=entry L k) (g:=entry L g) (h:=entry L h)
    (W:=coreArc L x y) l eq w ex sub diff ?_⟩
  intro n E c path
  obtain ⟨z,s,g⟩ := adj n E c
  exact ⟨z,core_simple l lx ly,sub,_,_,s.symm,core_strip path lx ly,g⟩

theorem Exchange.realize (p : Exchange m T f M X) (l : L.Nodup)
    (len : L.length=m+1) (cl : ClearCuts L U M) (v : Licensed L U T f H) :
    Realized L U X H := by
  cases p with
  | two ab bc cd dn k y ac bd =>
    exact realize_two l cl v ab bc cd (by omega) k y ac bd
  | four o dn kn hn k y z pat =>
    exact realize_four l cl v o (by omega) (by omega) (by omega) k y z pat

lemma Exchange.sub (p : Exchange m T f M X) : X ⊆ range (m+1) := by
  intro i hi
  cases p with
  | two ab bc cd dn k y ac bd =>
    simp only [mem_union,mem_Ioo] at hi
    rw [mem_range];omega
  | four o dn kn hn k y z pat =>
    have u := o.onX
    simp only [cutFour,mem_union,mem_Ioo] at hi
    rw [mem_range];omega

lemma Exchange.clear (p : Exchange m T f M X) : Disjoint X M := by
  apply disjoint_left.mpr
  intro i hi m
  cases p with
  | two ab bc cd dn k y ac bd =>
    rcases mem_union.mp hi with l|l
    · exact disjoint_left.mp k (Ioo_subset_Icc_self l) m
    exact disjoint_left.mp y (Ioo_subset_Icc_self l) m
  | four o dn kn hn k y z pat =>
    rcases mem_union.mp hi with l|l
    · rcases mem_union.mp l with l|l
      · have u := o.onX
        simp only [mem_union,mem_Ioo] at l
        exact disjoint_left.mp k (mem_Icc.mpr (by omega)) m
      exact disjoint_left.mp y (Ioo_subset_Icc_self l) m
    exact disjoint_left.mp z (Ioo_subset_Icc_self l) m
end CycleLengths.Shorten
