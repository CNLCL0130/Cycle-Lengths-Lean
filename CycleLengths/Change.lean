import CycleLengths.LeafSafety
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}

open Arrangement
variable {S D₀ Z P V W₀ : Row} {s : Stock} {r t δ u q₀ z : ℕ} {ε : ℚ}

variable {O : Row} {τ : ℕ → ℕ} {b₀ c₀ m₀ k₀ : ℕ}

universe v
variable {α : Type v} {Γ : SimpleGraph α} {Q : Segment Γ n}

structure Change (Q : Segment Γ n) (T M P : Row) (f : ℕ → ℕ) (d t a : ℕ)
    (N : List ℕ) (E : LinksSet) (Y : Row) (h j l g : ℕ) : Prop where
  indexed : Reroute (basePath n E) N
  arrows : E ⊆ arrowsE T f
  path : Reroute Q N
  centers : M ⊆ N.toFinset
  retain : ∀ i ∈ P, i ∈ N → ∀ y ∈ M, InnerEdge Q i y →
    Original N ({edge i y}) (pos N i) (pos N y)
  few : #E ≤ (n+1)/d
  loss : #T+#P ≤ #Y+#(P ∩ N.toFinset)+2*#(dropped n N)+(n+1)/d
  more : #(dropped n N) ≤ 2*#(Q.savings ∩ range #(dropped n N))+(n+1)/d
  order : n+1 ≤ 8*N.length
  counted : ∀ i ∈ Y, i<N.length ∧ i ≠ 0 ∧ entry N i ∈ T
  rows : Traced N (arrowsE T f) Y h j l g
  scheme : Excluding path.path Y h j l g
  suitable : ∀ b ≤ j, ∀ c ≤ l, ∀ e ≤ g, Segment.suitable 2400 t a (N.length-1) h b c e

lemma Shortened.change (c : Shortened n T f M P b₀ r k₀ m k g N E Y) (w : Wired Q T f)
    (close : ∀ i ∈ T, f i ∈ T) (dis : Disjoint T P)
    (dp : 0<d) (large : 178*d ≤ b₀) (hd : 48*t ≤ b₀) (sz : 8*a ≤ n+1) :
    Change Q T M P f d t a N E Y (2*capacity m k r) (44*k) (3*k) g := by
  obtain ⟨p,e,z⟩ := c.real w
  have bp : 0<b₀ := by omega
  have few : #E ≤ 0+(n+1)/d := divide_cost (t:=b₀) (c:=9) dp (by omega) (by
    rw [Nat.mul_zero,zero_add];exact c.few) bp
  refine ⟨c.path,c.arrows,p,c.centers,?_,by omega,divide_cost dp large c.loss bp,
    divide_cost dp (by omega) z bp,c.order.2,?_,c.rows,e,fun _ b _ l _ g => c.suitable hd bp sz b l g⟩
  · intro i hi x y hy r
    have u := List.mem_toFinset.mp (c.centers hy)
    exact ⟨survive_link c.path c.arrows close (disjoint_left.mp dis.symm hi) r.1 x u,
      by rw [read_pos x,read_pos u];exact mem_singleton_self _⟩
  intro i hi
  obtain ⟨a,b,_⟩ := traced_source c.rows hi
  exact ⟨a,b,traced_tail c.rows close hi⟩

/-- Uniform version of the shortening lemma. The star orientation can be replaced
by any bounded-indegree choice of incident unmarked chords on T. The original
vertices outside T, M and P need not be covered. -/
theorem lemma3_3 (d t a m₀ : ℕ) (dp : 0<d) :
    ∃ C : ℕ, 0<C ∧ ∀ n r : ℕ, C*(r+1) ≤ n+1 →
    ∀ {α : Type v} {Γ : SimpleGraph α} (Q : Segment Γ n) (T M P : Row) (f : ℕ → ℕ),
      T ⊆ range (n+1) → (∀ i ∈ T, f i ∈ T) → (∀ i, #(heads T f {i}) ≤ r) →
      (∀ i ∈ T, InnerEdge Q i (f i)) → M ⊆ range (n+1) → #M ≤ m₀ →
      P ⊆ range (n+1) → Disjoint T P →
      ∃ N E Y h j l g, Change Q T M P f d t a N E Y h j l g := by
  let b := 178*d+48*t+48
  obtain ⟨k₀,_,v⟩ := shortening b m₀ (by unfold b;omega)
  let C := 4*(b*k₀)+8*a+1
  refine ⟨C,by unfold C;omega,?_⟩
  intro n r size α Γ Q T M P f fit stay cap edge marks count p dis
  have high := (Nat.mul_le_mul_right (r+1) (by unfold C;omega : 4*(b*k₀) ≤ C)).trans size
  have low := (Nat.le_mul_of_pos_right C (Nat.succ_pos r)).trans size
  obtain ⟨m,k,g,N,E,Y,c⟩ := v n r high T f M P
    ⟨fit,fun i h => mem_range.mp (fit (stay i h))⟩ cap (fun i h => (edge i h).1) marks count p dis
  exact ⟨_,_,_,_,_,_,_,c.change (fun i h => (edge i h).2) stay dis dp
    (by unfold b;omega) (by unfold b;omega) (by unfold C at low;omega)⟩
end CycleLengths.Shorten
