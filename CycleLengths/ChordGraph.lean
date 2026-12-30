import CycleLengths.OutletBounds
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n i j a b d e k g h : ℕ} {P : Segment G n}
    {L : List ℕ} {T : Row} {f : ℕ → ℕ} {E F : LinksSet} {p q : Bool}

def chordGraph (E : LinksSet) : SimpleGraph ℕ where
  Adj i j := i ≠ j ∧ (apart i j=1 ∨ edge i j ∈ E)
  symm := by
    intro i j v
    rw [edge_symm,show apart j i=apart i j by unfold apart;omega]
    exact ⟨v.1.symm,v.2⟩
  loopless := fun _ v => v.1 rfl

lemma native_adj (E : LinksSet) (h : apart i j=1) : (chordGraph E).Adj i j :=
  ⟨fun e => by simp [e,apart] at h,.inl h⟩

def basePath (n : ℕ) (E : LinksSet) : Segment (chordGraph E) n where
  v := id
  inj := fun _ _ _ _ e => e
  edge := fun _ _ => native_adj E (by unfold apart id;omega)

def arrowsE (T : Row) (f : ℕ → ℕ) := T.image (arrow f)

lemma Wired.base (n : ℕ) (w : Wired P T f) : Wired (basePath n (arrowsE T f)) T f := by
  intro i hi
  exact ⟨fun e => (w _ hi).ne (congrArg P.v e),.inr (mem_image_of_mem (arrow f) hi)⟩

lemma Wired.real (w : Wired P T f) (hi : i ≤ n) (hj : j ≤ n)
    (u : (chordGraph (arrowsE T f)).Adj i j) : G.Adj (P.v i) (P.v j) := by
  rcases u.2 with t|t
  · unfold apart at t
    rcases (show i+1=j ∨ j+1=i by omega) with rfl|rfl
    · exact P.edge _ (by omega)
    exact (P.edge _ (by omega)).symm
  obtain ⟨x,hx,eq⟩ := mem_image.mp t
  rcases edge_eq.mp eq.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact w _ hx
  exact (w _ hx).symm

lemma chord_mono (s : E ⊆ F) (v : (chordGraph E).Adj i j) : (chordGraph F).Adj i j :=
  ⟨v.1,v.2.imp_right (fun h => s h)⟩

lemma Reroute.enlarge (v : Reroute (basePath n E) L) (s : E ⊆ F) :
    Reroute (basePath n F) L :=
  ⟨⟨v.strip.first,v.strip.last,v.strip.links.imp (fun _ _ e => chord_mono s e)⟩,v.simple,v.fit⟩

lemma Reroute.real (v : Reroute (basePath n (arrowsE T f)) L) (w : Wired P T f) :
    Reroute P L := by
  refine ⟨⟨v.strip.first,v.strip.last,?_⟩,v.simple,v.fit⟩
  apply List.chain'_iff_get.mpr
  intro i hi
  exact w.real (v.fit _ (List.get_mem _ _)) (v.fit _ (List.get_mem _ _))
    (List.chain'_iff_get.mp v.strip.links i hi)

lemma Choices.real (c : Choices (basePath n (arrowsE T f)) T' L R) (w : Wired P T f) :
    Choices P T' L R := by
  intro x hx
  obtain ⟨M,m,l,t⟩ := c _ hx
  exact ⟨M,m.real w,l,t⟩

lemma pair_extract {c : ℕ} (v : (chordGraph E).Adj a b) (w : (chordGraph E).Adj c d) :
    ∃ J ⊆ E, #J ≤ 2 ∧ ∀ F, J ⊆ F → (chordGraph F).Adj a b ∧ (chordGraph F).Adj c d := by
  let J := ({edge a b,edge c d} : LinksSet) ∩ E
  refine ⟨J,inter_subset_right,(card_le_card inter_subset_left).trans card_le_two,?_⟩
  intro F s
  exact ⟨⟨v.1,v.2.imp_right (fun t => s (mem_inter.mpr ⟨by simp,t⟩))⟩,
    ⟨w.1,w.2.imp_right (fun t => s (mem_inter.mpr ⟨by simp,t⟩))⟩⟩

lemma Fixed.extract (z : Fixed (basePath n E) p q a d e k g h) :
    ∃ J ⊆ E, #J ≤ 2 ∧ ∀ F, J ⊆ F → Fixed (basePath n F) p q a d e k g h := by
  by_cases t : (p && q)=true
  · simp only [Fixed,if_pos t] at z ⊢
    exact pair_extract z.1 z.2
  simp only [Fixed,if_neg t] at z ⊢
  exact pair_extract z.1 z.2
end CycleLengths.Shorten
