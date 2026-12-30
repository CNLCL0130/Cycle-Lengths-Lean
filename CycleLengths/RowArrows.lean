import CycleLengths.Seal
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}

open Arrangement
variable {S D₀ Z P V W₀ : Row} {s : Stock} {r t δ u q₀ z : ℕ} {ε : ℚ}


lemma Present.atTail (t : Present T f L) (x : i ∈ T) :
    retarget L f (pos L i)=pos L (f i) := by rw [retarget,read_pos (t.tail _ x)]

lemma Present.arrows (t : Present T f L) : Arrows L.length (placed L T) (retarget L f) := by
  constructor
  · intro i h
    obtain ⟨j,m,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (pos_lt (t.tail _ m))
  intro i h
  obtain ⟨j,m,rfl⟩ := mem_image.mp h
  rw [t.atTail m]
  exact pos_lt (t.head _ m)

lemma Present.capacity (t : Present S f L) (sub : S ⊆ T)
    (cap : ∀ x, #(heads T f {x}) ≤ r) (j) :
    #(heads (placed L S) (retarget L f) {j}) ≤ r := by
  have v : heads (placed L S) (retarget L f) {j} ⊆ placed L (heads T f {entry L j}) := by
    intro i h
    obtain ⟨g,k⟩ := mem_filter.mp h
    obtain ⟨x,l,rfl⟩ := mem_image.mp g
    rw [t.atTail l,mem_singleton] at k
    subst j
    exact mem_image_of_mem _ (mem_filter.mpr
      ⟨sub l,mem_singleton.mpr (read_pos (t.head _ l)).symm⟩)
  exact (card_le_card v).trans (card_image_le.trans (cap _))

lemma Present.wired (t : Present S f L) (w : Reroute (basePath n (arrowsE T f)) L)
    (sub : S ⊆ T) (sk : Skips T f) : Wired w.path (placed L S) (retarget L f) := by
  intro i h
  obtain ⟨x,l,rfl⟩ := mem_image.mp h
  change (chordGraph (arrowsE T f)).Adj (entry L (pos L x)) (entry L (retarget L f (pos L x)))
  rw [t.atTail l,read_pos (t.tail _ l),read_pos (t.head _ l)]
  exact ⟨by have := sk _ (sub l);omega,.inr (mem_image_of_mem (arrow f) (sub l))⟩

lemma Present.skips (t : Present S f L) (w : Reroute (basePath n E) L)
    (sub : S ⊆ T) (sk : Skips T f) (free : ∀ x ∈ S, arrow f x ∉ E) :
    Skips (placed L S) (retarget L f) := by
  intro i h
  obtain ⟨x,l,rfl⟩ := mem_image.mp h
  rw [t.atTail l]
  have e := (miss_iff w.simple (t.tail _ l) (t.head _ l)).mp (skipped_edge w sk (sub l) (free _ l))
  have neq : pos L x ≠ pos L (f x) := fun m => by
    have v := congrArg (entry L) m
    rw [read_pos (t.tail _ l),read_pos (t.head _ l)] at v
    have := sk _ (sub l);omega
  unfold apart at e;omega

lemma mem_entry_image (w : L.Nodup) (sub : X ⊆ range L.length) (m : i ∈ L) :
    i ∈ X.image (entry L) ↔ pos L i ∈ X := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rwa [pos_entry w (mem_range.mp (sub hx))]
  exact fun h => mem_image.mpr ⟨_,h,read_pos m⟩

lemma Present.cost (t : Present S f L) (w : L.Nodup) (sub : X ⊆ range L.length)
    (e : #F ≤ 4) : damage S f (X.image (entry L)) #F ≤
      damage (placed L S) (retarget L f) X 4 := by
  have k : #(enters S f (X.image (entry L))) ≤ #(enters (placed L S) (retarget L f) X) := by
    apply card_le_card_of_injOn (pos L)
    · intro i h
      obtain ⟨l,y⟩ := mem_filter.mp h
      obtain ⟨a,b⟩ := mem_sdiff.mp l
      rw [mem_entry_image w sub (t.tail _ a)] at b
      rw [mem_entry_image w sub (t.head _ a)] at y
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ a,b⟩,by rwa [t.atTail a]⟩
    exact fun _ h _ g => (List.idxOf_inj (t.tail _ (mem_sdiff.mp (mem_filter.mp h).1).1)
      (t.tail _ (mem_sdiff.mp (mem_filter.mp g).1).1)).mp
  rw [damage,damage,(image_drop w sub).2];omega

lemma keep_next (q : Present S f L) (e : N.toFinset=L.toFinset \ X) :
    Present (kept S f X F) f N := by
  constructor
  · intro i h
    obtain ⟨a,b,_⟩ := mem_filter.mp h
    rw [← List.mem_toFinset,e]
    exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr (q.tail _ a),b⟩
  intro i h
  obtain ⟨a,_,b,_⟩ := mem_filter.mp h
  rw [← List.mem_toFinset,e]
  exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr (q.head _ a),b⟩
end CycleLengths.Shorten
