import CycleLengths.StallPacking
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}


structure Replay (L N : List ℕ) (U X : Row) (F : LinksSet) : Prop where
  rest : N.toFinset=L.toFinset \ X
  path : ∀ {n E}, F ⊆ E → Reroute (basePath n E) L → Reroute (basePath n E) N
  change : ∀ {n E L'}, F ⊆ E → Reroute (basePath n E) L → Vary U L L' →
    Reroute (basePath n E) L' → ∃ N', Reroute (basePath n E) N' ∧ Vary U N N' ∧
      N'.length+L.length=L'.length+N.length

lemma Replay.shift (v : Replay L N U X F) (sub : F ⊆ E) (r : Reroute (basePath n E) L)
    (var : Vary U L L') (z : Reroute (basePath n E) L') (l : X ⊆ L.toFinset) :
    ∃ N', Reroute (basePath n E) N' ∧ Vary U N N' ∧
      #(dropped n N')=#(dropped n L')+#X := by
  obtain ⟨D,h,b,u⟩ := v.change sub r var z
  have y := card_sdiff_add_card_eq_card l
  rw [← v.rest,List.toFinset_card_of_nodup (v.path sub r).simple,List.toFinset_card_of_nodup r.simple] at y
  exact ⟨D,h,b,by have := h.size;have := z.size;omega⟩

def KeepsOptions (n : ℕ) (E : LinksSet) (U : Row) (L : List ℕ) (R : Row) (x : ℕ) :=
  ∀ b ∈ R, ∃ L', Reroute (basePath n E) L' ∧ Vary U L L' ∧ #(dropped n L')=x+b

lemma KeepsOptions.step (q : KeepsOptions n E U L R x) (r : Reroute (basePath n E) L)
    (v : Replay L N U X F) (sub : F ⊆ E) (l : X ⊆ L.toFinset) :
    KeepsOptions n E U N R (x+#X) := by
  intro b hb
  obtain ⟨L',p,a,w⟩ := q _ hb
  obtain ⟨N',j,k,e⟩ := v.shift sub r a p l
  exact ⟨N',j,k,by omega⟩

lemma KeepsOptions.real (q : KeepsOptions n E U L R x) (l : b ∈ R) :
    x+b ∈ (basePath n E).savings := by
  obtain ⟨L',r,_,h⟩ := q _ l
  exact h ▸ r.attainable

def ClearCuts (L : List ℕ) (U M : Row) :=
  ∀ a b, a ≤ b → b<L.length → entry L a ∉ U → Disjoint (Icc a b) M →
    ∀ j ∈ Icc a b, entry L j ∉ U

def Licensed (L : List ℕ) (U T : Row) (f : ℕ → ℕ) (E : LinksSet) :=
  ∀ i j, UsesArrow T f i j → entry L i ∉ U ∧ entry L j ∉ U ∧
    entry L i ≠ entry L j ∧ edge (entry L i) (entry L j) ∈ E

lemma image_drop (l : L.Nodup) (t : X ⊆ range L.length) :
    X.image (entry L) ⊆ L.toFinset ∧ #(X.image (entry L))=#X := by
  constructor
  · intro i h
    obtain ⟨j,k,rfl⟩ := mem_image.mp h
    exact List.mem_toFinset.mpr (entry_mem (mem_range.mp (t k)))
  apply card_image_of_injOn
  intro x hx y hy e
  rw [← pos_entry l (mem_range.mp (t hx)),e,pos_entry l (mem_range.mp (t hy))]

lemma sectionToFinset (L : List ℕ) (a b) :
    (sectionAt L (a+1) b).toFinset=(Ioo a b).image (entry L) := by
  ext
  simp only [List.mem_toFinset,section_mem,mem_image,mem_Ioo]
  exact ⟨fun ⟨j,x,y,e⟩ => ⟨j,⟨x,y⟩,e⟩,fun ⟨j,⟨x,y⟩,e⟩ => ⟨j,x,y,e⟩⟩

lemma clear_section (l : ClearCuts L U M) (e : a ≤ b) (h : b<L.length)
    (k : entry L a ∉ U) (d : Disjoint (Icc a b) M) :
    outside U (entry L a::sectionAt L (a+1) b++[entry L b]) := by
  intro i hi
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (rfl|g)|rfl
  · exact k
  · obtain ⟨j,x,y,rfl⟩ := section_mem.mp g
    exact l _ _ e h k d _ (mem_Icc.mpr (by omega))
  exact l _ _ e h k d _ (mem_Icc.mpr ⟨e,le_rfl⟩)
end CycleLengths.Shorten
