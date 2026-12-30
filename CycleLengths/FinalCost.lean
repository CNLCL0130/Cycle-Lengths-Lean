import CycleLengths.CarryRows
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}

open Arrangement
variable {S D₀ Z P V W₀ : Row} {s : Stock} {r t δ u q₀ z : ℕ} {ε : ℚ}

variable {O : Row} {τ : ℕ → ℕ} {b₀ c₀ m₀ k₀ : ℕ}

lemma Landing.mark (l : Landing n T f M P d r k₀ m L E O τ z)
    (sub : Disjoint (placed L M) (dropped m D)) :
    M ⊆ (D.map (entry L)).toFinset := by
  intro i h
  have e := List.mem_toFinset.mp (l.centers h)
  have a := pos_lt e
  rw [l.len] at a
  have b : pos L i ∈ D.toFinset := by
    by_contra p
    exact disjoint_left.mp sub (mem_image_of_mem _ h) (mem_sdiff.mpr ⟨mem_range.mpr a,p⟩)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_toFinset.mp b,read_pos e⟩)

lemma leaf_count (len : L.length=m+1) (P : Row) (D : List ℕ) :
    #(P ∩ L.toFinset) ≤ #(P ∩ (D.map (entry L)).toFinset)+#(dropped m D) := by
  have sub : P ∩ L.toFinset ⊆ (P ∩ (D.map (entry L)).toFinset) ∪ (dropped m D).image (entry L) := by
    intro i h
    obtain ⟨x,y⟩ := mem_inter.mp h
    have a := List.mem_toFinset.mp y
    by_cases b : pos L i ∈ D
    · exact mem_union_left _ (mem_inter.mpr ⟨x,List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨_,b,read_pos a⟩)⟩)
    have u := pos_lt a
    rw [len] at u
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_sdiff.mpr
      ⟨mem_range.mpr u,fun h => b (List.mem_toFinset.mp h)⟩,read_pos a⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

lemma Landing.score_bound (l : Landing n T f M P d r k₀ m L E O τ z)
    (tail : d*#(O \ Y) ≤ 150*(m+1)) (cost : d*#(dropped m D) ≤ 24*(m+1))
    (cnt : #(placed D Y)=#Y) (zu : z ≤ u) :
    d*(#T+#P) ≤ d*(score (placed D Y) P (D.map (entry L))+2*u)+178*(n+1) := by
  have b := card_sdiff_add_card_inter O Y
  have p : #(O ∩ Y) ≤ #Y := card_le_card inter_subset_right
  have a : score O P L+2*z ≤ score (placed D Y) P (D.map (entry L))+2*u+#(O \ Y)+#(dropped m D) := by
    have := leaf_count l.len P D
    unfold score
    omega
  have c := l.pay.trans (Nat.add_le_add_right (Nat.mul_le_mul_left d a) _)
  rw [Nat.mul_add d _ #(dropped m D),Nat.mul_add d _ #(O \ Y)] at c
  have := l.save
  omega

lemma Landing.long_bound (l : Landing n T f M P d r k₀ m L E O τ z)
    (cost : d*#(dropped m D) ≤ 24*(m+1)) (u : Reroute (basePath m F) D)
    (w : Reroute (basePath n H) (D.map (entry L))) :
    let a := #(dropped n (D.map (entry L)))
    z ≤ a ∧ d*a ≤ d*(2*#((basePath n (arrowsE T f)).savings ∩ range a))+27*(n+1) := by
  let a := #(dropped n (D.map (entry L)))
  have len := w.size
  rw [List.length_map] at len
  have y := u.size
  have x := l.save
  have h : a=z+(n-(m+z))+#(dropped m D) := by unfold a;omega
  have le : z ≤ a := by omega
  refine ⟨le,?_⟩
  have b := card_le_card (inter_subset_inter (Subset.refl (basePath n (arrowsE T f)).savings)
    (range_mono le))
  have t : z ≤ 2*#((basePath n (arrowsE T f)).savings ∩ range a)+2*((n+1)/d) := by
    have := l.early;omega
  have g := Nat.mul_le_mul_left d t
  rw [Nat.mul_add d,Nat.mul_left_comm d 2 ((n+1)/d)] at g
  have y' := congrArg (d*·) h
  dsimp only at y'
  rw [Nat.mul_add,Nat.mul_add] at y'
  have := Nat.mul_div_le (n+1) d
  have := l.extra
  change d*a ≤ d*(2*#((basePath n (arrowsE T f)).savings ∩ range a))+27*(n+1)
  omega

lemma Landing.edge_bound (l : Landing n T f M P d r k₀ m L E O τ z)
    (ctl : SizeControl d m k r g) (sz : #F ≤ g*4) (hi : k ≤ m+1) :
    d*#(E ∪ F.image (backEdge L)) ≤ 9*(n+1) := by
  have b := (card_union_le E (F.image (backEdge L))).trans
    (Nat.add_le_add_left (card_image_le.trans sz) _)
  apply (Nat.mul_le_mul_left d b).trans
  have s := ctl.root.trans ((Nat.sqrt_le_self k).trans hi)
  rw [Nat.mul_add,Nat.mul_one] at s
  rw [Nat.mul_add,← Nat.mul_assoc]
  have := l.size
  have := l.save
  omega
end CycleLengths.Shorten
