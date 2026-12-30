import CycleLengths.ReplayFour
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}

open Arrangement
variable {S D₀ Z : Row} {s : Stock}

def Sealed (U D : Row) (E : LinksSet) :=
  ∀ i j, (chordGraph E).Adj i j → i ∉ U → j ∈ U → i ∈ D

def halo (s : Stock) := strips s.marks 1 ∪ s.allowed.biUnion Stars.ends

lemma halo_size (s) : #(halo s) ≤ 3*#s.marks+2*#s.allowed :=
  (card_union_le _ _).trans (Nat.add_le_add
    ((strips_count _ _).trans (by omega)) (endpoints _))

lemma halo_sub (s) : s.marks ⊆ halo s :=
  fun i h => mem_union_left _ (mem_biUnion.mpr ⟨i,h,disk_mem.mpr (by omega)⟩)

lemma Sound.sealed (t : Sound n T f M s) : Sealed s.used (halo s) s.allowed := by
  intro i j h a b
  rcases h.2 with q|q
  · have u : ¬Disjoint (band i j) s.marks := fun z =>
      disjoint_left.mp (t.guard _ (solid_interval (inclusive _ _)) z _ (band_left _ _) a)
        (band_right _ _) b
    obtain ⟨x,k,y⟩ := not_disjoint_iff.mp u
    rw [band_mem] at k
    unfold apart at q
    exact mem_union_left _ (mem_biUnion.mpr ⟨x,y,disk_mem.mpr (by omega)⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,q,by simp [Stars.ends,edge];omega⟩)

def Outlying (U T : Row) (f : ℕ → ℕ) := ∀ i ∈ T, i ∉ U ∧ f i ∉ U

lemma Sealed.enlarge (z : Sealed U D₀ E) (a : Outlying U T f) (sub : F ⊆ arrowsE T f) :
    Sealed U D₀ (E ∪ F) := by
  intro i j h x y
  rcases h.2 with u|u
  · exact z _ _ (native_adj _ u) x y
  rcases mem_union.mp u with v|v
  · exact z _ _ ⟨h.1,.inr v⟩ x y
  obtain ⟨k,l,e⟩ := mem_image.mp (sub v)
  rcases edge_eq.mp e.symm with ⟨_,b⟩|⟨_,b⟩
  · exact ((a k l).2 (b ▸ y)).elim
  exact ((a k l).1 (b ▸ y)).elim

lemma Sealed.clear (z : Sealed U D₀ E) (r : Reroute (basePath n E) L) :
    ClearCuts L U (placed L D₀) := by
  intro a b _ h g d j l
  obtain ⟨p,q⟩ := mem_Icc.mp l
  clear l
  induction j,p using Nat.le_induction with
  | base => exact g
  | succ i l ih =>
    intro k
    have w : (chordGraph E).Adj (entry L i) (entry L (i+1)) :=
      r.path.edge i (by omega)
    have t := z _ _ w (ih (by omega)) k
    exact disjoint_left.mp d (mem_Icc.mpr ⟨l,by omega⟩)
      (mem_image.mpr ⟨_,t,pos_entry r.simple (by omega)⟩)

def retarget (L : List ℕ) (f : ℕ → ℕ) (i : ℕ) := pos L (f (entry L i))

structure Present (T : Row) (f : ℕ → ℕ) (L : List ℕ) : Prop where
  tail : ∀ i ∈ T, i ∈ L
  head : ∀ i ∈ T, f i ∈ L

lemma Present.licensed (t : Present T f L) (a : Outlying U T f) (skip : Skips T f) :
    Licensed L U (placed L T) (retarget L f) (arrowsE T f) := by
  intro i j h
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨k,l,rfl⟩ := mem_image.mp hx
  rw [arrow,retarget,read_pos (t.tail _ l)] at e
  have p := t.tail _ l
  have q := t.head _ l
  have ne := skip _ l
  have v := a _ l
  rcases edge_eq.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [read_pos p,read_pos q]
    exact ⟨v.1,v.2,by omega,mem_image_of_mem (arrow f) l⟩
  rw [read_pos p,read_pos q,edge_symm]
  exact ⟨v.2,v.1,by omega,mem_image_of_mem (arrow f) l⟩
end CycleLengths.Shorten
