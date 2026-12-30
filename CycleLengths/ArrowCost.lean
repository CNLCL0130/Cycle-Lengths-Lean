import CycleLengths.Stars
import CycleLengths.MiddleArc
namespace CycleLengths.Shorten
open Finset Mesh
abbrev LinksSet := Finset (ℕ × ℕ)
variable {T M U X Y : Row} {f : ℕ → ℕ} {A : LinksSet}

def edge (x y : ℕ) := (min x y,max x y)
def arrow (f : ℕ → ℕ) (x : ℕ) := edge x (f x)
def heads (T : Row) (f : ℕ → ℕ) (U : Row) := T.filter (fun x => f x ∈ U)
def between (T : Row) (f : ℕ → ℕ) (X Y : Row) := (T ∩ X).filter (fun x => f x ∈ Y)
def enters (T : Row) (f : ℕ → ℕ) (U : Row) := (T \ U).filter (fun x => f x ∈ U)
def damage (T : Row) (f : ℕ → ℕ) (U : Row) (e : ℕ) := #U+#(enters T f U)+2*e

def kept (T : Row) (f : ℕ → ℕ) (U : Row) (A : LinksSet) :=
  T.filter (fun x => x ∉ U ∧ f x ∉ U ∧ arrow f x ∉ A)

lemma edge_symm (x y : ℕ) : edge x y=edge y x := by simp [edge,min_comm,max_comm]

lemma incident (f : ℕ → ℕ) (x : ℕ) : x ∈ Stars.ends (arrow f x) := by
  simp [arrow,edge,Stars.ends]
  omega

lemma endpoints (A : LinksSet) : #(A.biUnion Stars.ends) ≤ 2*#A := by
  rw [Nat.mul_comm]
  exact card_biUnion_le_card_mul _ _ _ (fun _ _ => card_le_two)

lemma heads_partition (T U : Row) (f : ℕ → ℕ) :
    #(heads T f U) = #(between T f U U)+#(enters T f U) := by
  have e : heads T f U=between T f U U ∪ enters T f U := by
    ext x
    simp only [heads,between,enters,mem_filter,mem_union,mem_inter,mem_sdiff]
    tauto
  rw [e,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro x hx hy
  exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_inter.mp (mem_filter.mp hx).1).2

lemma lost_subset (T f U A) : T \ kept T f U A ⊆ T ∩ U ∪ enters T f U ∪ A.biUnion Stars.ends := by
  intro x hx
  obtain ⟨e,g⟩ := mem_sdiff.mp hx
  by_cases out : x ∈ U
  · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨e,out⟩))
  by_cases y : f x ∈ U
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨e,out⟩,y⟩))
  have h : arrow f x ∈ A := by
    by_contra u
    exact g (mem_filter.mpr ⟨e,out,y,u⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,h,incident _ _⟩)

lemma unmarked_loss (T f U A) :
    #(T \ kept T f U A) ≤ #(T ∩ U)+#(enters T f U)+2*#A :=
  (card_le_card (lost_subset T f U A)).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (endpoints _)))

/-- M is the set of marked leaves. All their centres survive. -/
theorem vertex_cost (d : Disjoint T M) (f U A) :
    #T+#M ≤ #(kept T f U A)+#(M \ U)+damage T f U #A := by
  have s : kept T f U A ⊆ T := filter_subset _ _
  have a := card_sdiff_add_card_eq_card s
  have b := card_sdiff_add_card_inter M U
  have loss := unmarked_loss T f U A
  have v : #(T ∩ U)+#(M ∩ U) ≤ #U := by
    rw [← card_union_of_disjoint (d.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  unfold damage;omega

theorem edge_cost (T f U A) :
    #((T.image (arrow f)) \ (kept T f U A).image (arrow f)) ≤ damage T f U #A := by
  have e : (T.image (arrow f)) \ (kept T f U A).image (arrow f) ⊆
      (T \ kept T f U A).image (arrow f) := by
    intro x hx
    obtain ⟨h,g⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,fun z => g (mem_image_of_mem _ z)⟩,rfl⟩
  exact (card_le_card e).trans (card_image_le.trans ((unmarked_loss T f U A).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (card_le_card inter_subset_right) _) _)))

theorem arrow_budget (T : Row) (f : ℕ → ℕ) (I : Row) :
    #((T ∩ I) ∪ heads T f I) ≤ #I+#(heads T f I) :=
  (card_union_le _ _).trans (Nat.add_le_add_right (card_le_card inter_subset_right) _)
end CycleLengths.Shorten
