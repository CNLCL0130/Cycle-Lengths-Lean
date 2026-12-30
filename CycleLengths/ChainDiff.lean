import CycleLengths.Differences
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
open scoped Pointwise
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {C : Tracks G a b}
  {S T : Row} {f : ℕ → ℕ} {w z : ℕ} {p q : Bool}

lemma union_fits (h : C.Fits S f) (g : C.Fits T f) : C.Fits (S ∪ T) f := by
  intro i hi
  exact (mem_union.mp hi).elim (h i) (g i)

lemma flex_list (L : List Row) (pw : L.Pairwise (Before f))
    (h : ∀ B ∈ L, C.Fits B f ∧ Block f B) :
    ∃ i j, C.Flex (rows L) f i ∧ C.Ready (rows L) f j ∧ mass L ≤ 12*(i+j)+4 := by
  match L with
  | [] => exact ⟨0,0,flex_zero,ready_zero,by simp [mass]⟩
  | [X] =>
    obtain ⟨u,v⟩ := h X (by simp)
    obtain ⟨i,r,t⟩ := flex_block u v
    exact ⟨i,0,by simpa [rows] using r,ready_zero,by simp [mass];omega⟩
  | X :: Y :: L =>
    obtain ⟨u,v⟩ := h X (by simp)
    obtain ⟨r,s⟩ := h Y (by simp)
    simp only [List.pairwise_cons,List.forall_mem_cons] at pw h
    obtain ⟨⟨xy,xl⟩,yl,q⟩ := pw
    obtain ⟨k,g,c⟩ := flex_pair u r v s xy
    have le : mass (X :: Y :: L) = #X+#Y+mass L := by simp [mass,add_assoc]
    rw [rows,rows,← union_assoc,le]
    by_cases empty : L=[]
    · exact ⟨k,0,g.mono subset_union_left,ready_zero,by simp [empty,mass];omega⟩
    have nt : (rows L).Nonempty := by
      cases L with
      | nil => contradiction
      | cons A L =>
        obtain ⟨x,hx⟩ := (h.2.2 A (by simp)).2.pos
        exact ⟨x,rows_iff.mpr ⟨A,by simp,hx⟩⟩
    have ns : (X ∪ Y).Nonempty := v.pos.mono subset_union_left
    have d : Before f (X ∪ Y) (rows L) := by
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact before_rows xl _ hi
      exact before_rows yl _ hi
    obtain ⟨i,j,fi,rj,t⟩ := flex_list L q h.2.2
    exact ⟨k+j,i,g.add rj ns nt d,fi.prepend (union_fits u r) ns nt d,by omega⟩
termination_by L.length

theorem many_diffs (h : C.Fits S f) :
    ∃ n, C.Flex S f n ∧ #S ≤ 72*n+12 := by
  obtain ⟨L,p,q,k⟩ := blocks f S
  have sub := rows_sub (fun _ hx => (q _ hx).1)
  obtain ⟨i,j,u,v,c⟩ := flex_list L p (fun _ hx => ⟨h.sub (q _ hx).1,(q _ hx).2⟩)
  rcases le_total i j with l|l
  · have w : C.Flex (rows L) f j := ⟨true,true,v _ _⟩
    exact ⟨j,w.mono sub,by omega⟩
  exact ⟨i,u.mono sub,by omega⟩

lemma extend_differences {B H : Row} (h : C.Flex S f w)
    (fb : C.Fits B f) (fh : C.Fits H f)
    (ns : S.Nonempty) (nb : B.Nonempty) (nh : H.Nonempty)
    (bs : Before f B S) (bh : Before f B H) (sh : Before f S H)
    (p : Bool) (q : Bool) :
    ∃ D : Finset ℤ, w+1 ≤ #D ∧ ∀ z ∈ D, ∃ i j : ℤ,
      C.Transit (B ∪ S ∪ H) f p q i ∧ C.Transit (B ∪ S ∪ H) f p q j ∧ i-j=z := by
  have r := h.prepend fb nb ns bs p p
  obtain ⟨x,y,K,c,m⟩ := r
  obtain ⟨a,u⟩ := switch fh nh x q
  obtain ⟨b,v⟩ := switch fh nh y q
  have d : Before f (B ∪ S) H := by
    intro i hi
    rcases mem_union.mp hi with t|t
    · exact bh _ t
    exact sh _ t
  have ne := nb.mono (show B ⊆ B ∪ S from subset_union_left)
  refine ⟨K+{a-b},by rwa [card_add_singleton],?_⟩
  intro z hz
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp hz
  obtain ⟨k,l,g,e,t⟩ := m i hi
  rw [mem_singleton.mp hj]
  exact ⟨_,_,g.add u ne nh d,e.add v ne nh d,by omega⟩
end CycleLengths.Links.Tracks
