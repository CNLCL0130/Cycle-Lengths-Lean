import CycleLengths.BreakCycle
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G (n+1)} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

variable {p q : ℕ → ℕ}

variable {F : C.Forest} {A B : Row}

lemma zone_sub (F : C.Forest) (A : Row) : F.zone A ⊆ range (n+1) := filter_subset _ _
lemma leaf_sub (F : C.Forest) (M : Row) : F.leaves M ⊆ range (n+1) :=
  Subset.trans sdiff_subset (zone_sub _ _)

lemma relabel_arrows (hz : z<n+1) (w : F.Orientation f) (A : Row) :
    (∀ i ∈ relabel n z (F.zone A), pointTo n z f i ∈ relabel n z (F.zone A)) ∧
    (∀ i ∈ relabel n z (F.zone A), InnerEdge (line C hz) i (pointTo n z f i)) := by
  constructor
  · intro i h
    obtain ⟨x,m,rfl⟩ := mem_image.mp h
    rw [point_read hz (mem_range.mp (zone_sub F A m))]
    exact mem_image_of_mem _ (w.stay m)
  intro i h
  obtain ⟨x,m,rfl⟩ := mem_image.mp h
  have b := mem_range.mp (zone_sub F A m)
  rw [point_read hz b]
  exact line_chord hz b (w.bd x b) (w.chord x b)

lemma relabel_cap (hz : z<n+1) (w : F.Orientation f) (b : ∀ i ∈ A, F.size i ≤ r) (j : ℕ) :
    #(heads (relabel n z (F.zone A)) (pointTo n z f) {j}) ≤ r := by
  have s : heads (relabel n z (F.zone A)) (pointTo n z f) {j} ⊆
      relabel n z (heads (F.zone A) f {rot (n+1) z j}) := by
    intro i h
    obtain ⟨e,v⟩ := mem_filter.mp h
    obtain ⟨x,m,rfl⟩ := mem_image.mp e
    have a := mem_range.mp (zone_sub F A m)
    rw [point_read hz a,mem_singleton] at v
    subst j
    exact mem_image_of_mem _ (mem_filter.mpr ⟨m,mem_singleton.mpr (shift_undo hz (w.bd _ a)).symm⟩)
  exact (card_le_card s).trans (card_image_le.trans (w.heads b _))

lemma relabel_marked (hz : z<n+1) (zm : z ∈ M) (a : Disjoint A M) (cnt : #M ≤ m) :
    OnPath (line C hz) (relabel n z (F.zone A)) (relabel n z M) (relabel n z (F.leaves M))
      (pointTo n z F.f) m := by
  refine ⟨relabel_dis hz (zone_sub _ _) (leaf_sub _ _) ((F.zone_dis a).mono_right sdiff_subset),
    relabel_sub _ _ _,?_,card_image_le.trans cnt,?_,?_⟩
  · intro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    have b := shift_inj hz (mem_range.mp (leaf_sub F M hx)) hz (e.trans (shift_first hz).symm)
    exact (mem_sdiff.mp hx).2 (b ▸ zm)
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨u,v,_⟩ := Stars.leaves_adj hx
    rw [point_read hz u]
    exact mem_image_of_mem _ v
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨u,_,v⟩ := Stars.leaves_adj hx
  rw [point_read hz u]
  exact (line_chord hz u (F.bound _ u) v).2

lemma relabel_first (hz : z<n+1) (zm : z ∈ M) (s : M ⊆ F.centres) :
    F.size z ≤ #(rootSet (relabel n z (F.leaves M)) (pointTo n z F.f))+1 := by
  let X := F.zone {z}
  have sub : relabel n z X ⊆ insert 0 (rootSet (relabel n z (F.leaves M)) (pointTo n z F.f)) := by
    intro i hi
    obtain ⟨x,h,rfl⟩ := mem_image.mp hi
    obtain ⟨b,e⟩ := mem_filter.mp h
    rw [mem_singleton] at e
    by_cases a : x ∈ M
    · have t := (mem_filter.mp (s a)).2
      rw [show x=z by omega,shift_first hz];exact mem_insert_self _ _
    apply mem_insert_of_mem
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨b,e ▸ zm⟩,a⟩),by rw [point_read hz (mem_range.mp b),e,shift_first hz]⟩
  have l := (card_le_card sub).trans (card_insert_le _ _)
  rw [relabel_size hz (zone_sub F {z}),Stars.zone_count,sum_singleton] at l
  exact l
end CycleLengths.Cutting
