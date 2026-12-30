import CycleLengths.RowArrows
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}

open Arrangement
variable {S D₀ Z P V W₀ : Row} {s : Stock} {r t δ u q₀ z : ℕ} {ε : ℚ}


def score (S P : Row) (L : List ℕ) := #S+#(P ∩ L.toFinset)

structure Current (n : ℕ) (T : Row) (f : ℕ → ℕ) (M U D₀ R : Row)
    (L : List ℕ) (E : LinksSet) (S : Row) (z : ℕ) : Prop where
  path : Reroute (basePath n E) L
  arrows : E ⊆ arrowsE T f
  sealed : Sealed U D₀ E
  centers : M ⊆ L.toFinset
  sub : S ⊆ T
  live : Present S f L
  outside : Outlying U S f
  free : ∀ i ∈ S, arrow f i ∉ E
  options : KeepsOptions n (arrowsE T f) U L R z

lemma Current.route (c : Current n T f M U D₀ R L E S z) :
    Reroute (basePath n (arrowsE T f)) L := c.path.enlarge c.arrows

lemma Current.apply (c : Current n T f M U D₀ R L E S z)
    (v : Replay L N U X F) (l : X ⊆ L.toFinset) (y : Disjoint M X)
    (u : F ⊆ arrowsE S f) :
    Current n T f M U D₀ R N (E ∪ F) (kept S f X F) (z+#X) := by
  have sub : F ⊆ arrowsE T f := u.trans (image_subset_image c.sub)
  have a : kept S f X F ⊆ S := filter_subset _ _
  refine ⟨v.path subset_union_right (c.path.enlarge subset_union_left),union_subset c.arrows sub,
    c.sealed.enlarge c.outside u,?_,a.trans c.sub,keep_next c.live v.rest,
    fun _ h => c.outside _ (a h),?_,c.options.step c.route v sub l⟩
  · rw [v.rest]
    exact fun _ h => mem_sdiff.mpr ⟨c.centers h,disjoint_left.mp y h⟩
  intro i hi m
  exact (mem_union.mp m).elim (c.free _ (a hi)) (mem_filter.mp hi).2.2.2

lemma Exchange.avoids (q : Exchange m S f (placed L D₀) X)
    (w : L.Nodup) (len : L.length=m+1) (sub : M ⊆ D₀) :
    Disjoint M (X.image (entry L)) := by
  apply disjoint_left.mpr
  intro i y h
  obtain ⟨j,g,rfl⟩ := mem_image.mp h
  exact disjoint_left.mp q.clear g (mem_image.mpr
    ⟨_,sub y,pos_entry w (by rw [len];exact mem_range.mp (q.sub g))⟩)

lemma score_cost (dis : Disjoint T P) (sub : S ⊆ T) (f F)
    (eq : N.toFinset=L.toFinset \ X) :
    score S P L ≤ score (kept S f X F) P N + damage S f X #F := by
  have v := vertex_cost (dis.mono sub (inter_subset_left (s₂:=L.toFinset))) f X F
  have e : P ∩ N.toFinset = (P ∩ L.toFinset) \ X := by
    rw [eq];ext;simp only [mem_inter,mem_sdiff];tauto
  rwa [score,score,e]

theorem Current.exchange (c : Current n T f M U D₀ R L E S z)
    (sk : Skips T f) (dis : Disjoint T P) (sub : M ⊆ D₀)
    (len : L.length=m+1)
    (q : Exchange m (placed L S) (retarget L f) (placed L D₀) X)
    (cheap : Cheap (placed L S) (retarget L f) ε t δ X 4) :
    ∃ N F Y, Current n T f M U D₀ R N F Y (z+#X) ∧
      N.length+#X=L.length ∧ #F ≤ #E+4 ∧
      (score S P L:ℚ) ≤ score Y P N+(2+ε)*#X := by
  have w := c.path.simple
  have fit : X ⊆ range L.length := by rw [len];exact q.sub
  have s := c.live.licensed c.outside (fun _ h => sk _ (c.sub h))
  obtain ⟨F,y,b,N,v⟩ := q.realize w len (c.sealed.clear c.path) s
  obtain ⟨l,e⟩ := image_drop w fit
  have a := c.apply v l (q.avoids w len sub) y
  rw [e] at a
  have r := card_sdiff_add_card_eq_card l
  rw [← v.rest,List.toFinset_card_of_nodup a.path.simple,List.toFinset_card_of_nodup w,e] at r
  refine ⟨N,_,_,a,r,(card_union_le _ _).trans (by omega),?_⟩
  have k := (score_cost dis c.sub f F v.rest).trans (Nat.add_le_add_left (c.live.cost w fit b) _)
  apply le_trans (Nat.cast_le.mpr k)
  rw [Nat.cast_add]
  exact add_le_add le_rfl cheap.2.2
end CycleLengths.Shorten
