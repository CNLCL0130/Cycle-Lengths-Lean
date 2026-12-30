import CycleLengths.Shortened
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}

open Arrangement
variable {S D₀ Z P V W₀ : Row} {s : Stock} {r t δ u q₀ z : ℕ} {ε : ℚ}

variable {O : Row} {τ : ℕ → ℕ} {b₀ c₀ m₀ k₀ : ℕ}

lemma traced_source (s : Traced N E Y h j k g) (hi : i ∈ Y) :
    i<N.length ∧ i ≠ 0 ∧ ∃ j<N.length, Original N E i j := by
  obtain ⟨A,I,J,K,_,_,_,z,v⟩ := s
  have aux {X} (e : X ⊆ range (N.length-1+1)) (m : i ∈ X) (p : 0 ∉ X)
      (w : Witnesses N E Y X) : i<N.length ∧ i ≠ 0 ∧ ∃ j<N.length, Original N E i j := by
    have b := mem_range.mp (e m)
    have n : i ≠ 0 := fun t => p (t ▸ m)
    obtain ⟨j,u,g⟩ := w _ m hi
    have := mem_range.mp (e u)
    exact ⟨by omega,n,j,by omega,g⟩
  rcases v.cover _ hi with ⟨t,ht,m⟩|⟨a,ha,b⟩
  · exact aux (v.single _ ht).1.fit m (z.1 _ ht) (v.supplied.1 _ ht)
  exact aux (union_subset (v.pair _ ha).1.fit (v.pair _ ha).2.1.fit) b
    (fun x => (mem_union.mp x).elim (z.2 _ ha).1 (z.2 _ ha).2) (v.supplied.2 _ ha).1

lemma traced_tail (s : Traced N (arrowsE T f) Y h j k g)
    (a : ∀ i ∈ T, f i ∈ T) (hi : i ∈ Y) : entry N i ∈ T := by
  obtain ⟨_,_,_,_,_,e⟩ := traced_source s hi
  obtain ⟨j,z,u⟩ := mem_image.mp e
  rcases edge_eq.mp u.symm with ⟨x,_⟩|⟨x,_⟩
  · rwa [x]
  rw [x];exact a j z

lemma survive_link (w : Reroute (basePath n E) N) (sub : E ⊆ arrowsE T f)
    (a : ∀ i ∈ T, f i ∈ T) (m : i ∉ T) (b : i+1<j ∨ j+1< i)
    (l : i ∈ N) (r : j ∈ N) : pos N i+1<pos N j ∨ pos N j+1<pos N i := by
  have p : missingEdge i j N := by
    apply w.strip.links.imp
    intro x y p e
    change (chordGraph E).Adj x y at p
    rcases p.2 with s|s
    · unfold apart at s
      rcases edge_eq.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    rw [e] at s
    obtain ⟨z,h,u⟩ := mem_image.mp (sub s)
    rcases edge_eq.mp u.symm with ⟨x,_⟩|⟨x,_⟩
    · exact m (x ▸ h)
    exact m (x ▸ a _ h)
  have k := (miss_iff w.simple l r).mp p
  have ne : pos N i ≠ pos N j := fun e => by have := (List.idxOf_inj l r).mp e;omega
  unfold apart at k;omega

lemma divide_cost {a b c : ℕ} (p : 0<d) (big : c*d ≤ t)
    (x : t*a ≤ t*b+c*(n+1)) (tp : 0<t) : a ≤ b+(n+1)/d := by
  have f : t*(a-b) ≤ c*(n+1) := by rw [Nat.mul_sub];omega
  have e : a-b ≤ (n+1)/d := by
    apply (Nat.le_div_iff_mul_le p).mpr
    apply Nat.le_of_mul_le_mul_left _ tp
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right d f).trans (by rw [Nat.mul_right_comm];exact Nat.mul_le_mul_right _ big)
  omega
end CycleLengths.Shorten
