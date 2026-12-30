import CycleLengths.StopPack
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}

open Arrangement
variable {S D₀ Z P V W₀ : Row} {s : Stock} {r t δ u q₀ z : ℕ} {ε : ℚ}

variable {O : Row} {τ : ℕ → ℕ} {b₀ c₀ m₀ k₀ : ℕ}

def backEdge (L : List ℕ) (e : ℕ × ℕ) := edge (entry L e.1) (entry L e.2)

lemma backEdge_apply (L i j) : backEdge L (edge i j)=edge (entry L i) (entry L j) := by
  rcases le_total i j with h|h
  · simp only [backEdge,edge,min_eq_left h,max_eq_right h]
  simp only [backEdge,edge,min_eq_right h,max_eq_left h]
  exact edge_symm _ _

lemma Landing.sub_edges (l : Landing n T f M P d r k₀ m L E O τ z) (u : F ⊆ arrowsE O τ) :
    E ∪ F.image (backEdge L) ⊆ arrowsE T f := by
  refine union_subset l.arrows ?_
  intro e he
  obtain ⟨j,h,rfl⟩ := mem_image.mp he
  obtain ⟨i,a,rfl⟩ := mem_image.mp (u h)
  rw [arrow,backEdge_apply];exact l.link i a

variable {α : Type*} {Γ : SimpleGraph α} {Q : Segment Γ n}

def Reroute.along (w : Reroute Q L) (len : L.length=m+1) : Segment Γ m where
  v i := Q.v (entry L i)
  inj i j u v := w.path.inj i j (by omega) (by omega)
  edge i u := w.path.edge i (by omega)

lemma Landing.wire (l : Landing n T f M P d r k₀ m L E O τ z) (w : Reroute Q L)
    (wire : Wired Q T f) : Wired (w.along l.len) O τ := by
  intro i hi
  have a := mem_range.mp (l.fit.sub hi)
  have b := l.fit.fit i hi
  have g := l.len
  have x := w.fit _ (entry_mem (by omega : i<L.length))
  have y := w.fit _ (entry_mem (by omega : τ i<L.length))
  exact wire.real x y ⟨fun e => by
    have := w.path.inj i (τ i) (by omega) (by omega) (congrArg Q.v e)
    have := l.skip i hi;omega,.inr (l.link i hi)⟩

lemma Reroute.overlay (w : Reroute (basePath n E) L) (len : L.length=m+1)
    (v : Reroute (basePath m F) D) : Reroute (basePath n (E ∪ F.image (backEdge L)))
      (D.map (entry L)) := by
  have fit {i} (h : i ∈ D) : i<L.length := by have := v.fit i h;omega
  have inj {i j} (a : i ∈ D) (b : j ∈ D) : entry L i=entry L j → i=j :=
    w.path.inj i j (by have := fit a;omega) (by have := fit b;omega)
  refine ⟨⟨?_,?_,?_⟩,v.simple.map_on (fun _ a _ b => inj a b),?_⟩
  · rw [List.head?_map,v.strip.first]; exact congrArg some w.strip.start
  · rw [List.getLast?_map,v.strip.last]; exact congrArg some (show entry L m=n by simpa [len] using w.strip.finish)
  · apply (List.chain'_map _).mpr
    have aux (i j) (a : i ∈ D) (b : j ∈ D) (e : (chordGraph F).Adj i j) :
        (chordGraph (E ∪ F.image (backEdge L))).Adj (entry L i) (entry L j) := by
      rcases e.2 with t|t
      · apply chord_mono subset_union_left
        unfold apart at t
        have := fit a
        have := fit b
        rcases (show i+1=j ∨ j+1=i by omega) with rfl|rfl
        · exact w.path.edge _ (by omega)
        exact (w.path.edge _ (by omega)).symm
      exact ⟨fun u => e.1 (inj a b u),.inr (mem_union_right _
        (mem_image.mpr ⟨_,t,backEdge_apply _ _ _⟩))⟩
    exact List.chain'_iff_get.mpr fun i hi =>
      aux _ _ (List.get_mem _ _) (List.get_mem _ _) (List.chain'_iff_get.mp v.strip.links i hi)
  intro x hx
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp hx
  exact w.fit _ (entry_mem (fit h))

lemma entry_map (f : ℕ → ℕ) (h : i < D.length) : entry (D.map f) i=f (entry D i) := by
  rw [entry_eq (by rwa [List.length_map]),List.getElem_map,entry_eq h]
end CycleLengths.Shorten
