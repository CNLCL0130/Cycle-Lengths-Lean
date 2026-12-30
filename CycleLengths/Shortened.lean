import CycleLengths.FinalCost
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}

open Arrangement
variable {S D₀ Z P V W₀ : Row} {s : Stock} {r t δ u q₀ z : ℕ} {ε : ℚ}

variable {O : Row} {τ : ℕ → ℕ} {b₀ c₀ m₀ k₀ : ℕ}

/-- A shortening certificate on the original numbered path. N is the entire
new order. Its permissible non-path edges E are explicitly accounted for.
Y consists of positions in N. P consists of original marked leaves. -/
structure Shortened (n : ℕ) (T : Row) (f : ℕ → ℕ) (M P : Row) (d r k₀ m k g : ℕ)
    (N : List ℕ) (E : LinksSet) (Y : Row) : Prop where
  path : Reroute (basePath n E) N
  arrows : E ⊆ arrowsE T f
  centers : M ⊆ N.toFinset
  few : d*#E ≤ 9*(n+1)
  loss : d*(#T+#P) ≤ d*(score Y P N+2*#(dropped n N))+178*(n+1)
  more : d*#(dropped n N) ≤ d*(2*#((basePath n (arrowsE T f)).savings ∩
    range #(dropped n N)))+27*(n+1)
  order : m ≤ n ∧ n+1 ≤ 8*N.length
  low : d*k ≤ m+1
  high : k ≤ k₀
  scale : SizeControl d m k r g
  rows : Traced N (arrowsE T f) Y (2*capacity m k r) (44*k) (3*k) g

lemma Landing.finish (l : Landing n T f M P d r k₀ m L E O τ z)
    (hd : 48 ≤ d) (hi : d*k₀*(r+1) ≤ m+1) (marks : #M ≤ k₀) :
    ∃ k g N F Y, Shortened n T f M P d r k₀ m k g N F Y := by
  have a : #(placed L M) ≤ k₀ := card_image_le.trans marks
  obtain ⟨k,up,g,D,W,Y,F,v,ctl,w,cost⟩ := lemma3_9.{0} l.pack l.fit l.cap l.skip
    (by omega) hi ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d a)).trans hi)
  have p := l.path.overlay l.len v.route
  obtain ⟨u,t,y⟩ := v.loss w
  obtain ⟨zu,b⟩ := l.long_bound u v.route p
  have low := (Nat.mul_le_mul_left d up).trans ((Nat.le_mul_of_pos_right (d*k₀)
    (Nat.succ_pos r)).trans hi)
  refine ⟨k,g,_,_,_,p,l.sub_edges v.edges,l.mark t,l.edge_bound ctl v.size
    ((Nat.le_mul_of_pos_left _ (by omega : 0<d)).trans low),l.score_bound cost u y zu,b,
    ⟨by have := l.save;omega,?_⟩,low,up,ctl,l.trace v.trace⟩
  rw [List.length_map]
  have := (Nat.mul_le_mul_right _ hd).trans u
  have := v.route.size
  have := l.near
  omega

theorem shortening (d m₀ : ℕ) (hd : 48 ≤ d) :
    ∃ k₀ ≥ m₀+1, ∀ n r : ℕ, 4*(d*k₀)*(r+1) ≤ n+1 → ∀ T f M P,
      Arrows (n+1) T f → (∀ i, #(heads T f {i}) ≤ r) → Skips T f →
      M ⊆ range (n+1) → #M ≤ m₀ → P ⊆ range (n+1) → Disjoint T P →
      ∃ m k g N E Y, Shortened n T f M P d r k₀ m k g N E Y := by
  obtain ⟨k₀,p,v⟩ := landing_exists d m₀ (by omega)
  refine ⟨k₀,p,?_⟩
  intro n r hi T f M P ar cap sk fit cnt sub dis
  rw [Nat.mul_assoc 4] at hi
  have y := Nat.mul_le_mul_right (r+1) (Nat.le_mul_of_pos_left k₀ (by omega : 0<d))
  obtain ⟨m,L,E,O,τ,z,l⟩ := v n r (by omega) T f M P ar cap sk fit cnt sub dis
  exact ⟨m,l.finish hd (by have := l.near;omega) (by omega)⟩

variable {α : Type*} {Γ : SimpleGraph α} {Q : Segment Γ n}

lemma Shortened.real (c : Shortened n T f M P d r k₀ m k g N E Y) (w : Wired Q T f) :
    ∃ v : Reroute Q N, Excluding v.path Y (2*capacity m k r) (44*k) (3*k) g ∧
      d*#(dropped n N) ≤ d*(2*#(Q.savings ∩ range #(dropped n N)))+27*(n+1) := by
  have r' := (c.path.enlarge c.arrows).real w
  refine ⟨r',traced_real c.rows w r',c.more.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card
      (inter_subset_inter (savings_real w) (Subset.refl _))))) _)⟩

lemma Shortened.suitable (c : Shortened n T f M P d r k₀ m k g N E Y)
    (hd : 48*t ≤ d) (dp : 0<d) (sz : 8*a ≤ n+1) {j l x : ℕ}
    (b : j ≤ 44*k) (e : l ≤ 3*k) (f : x ≤ g) :
    Segment.suitable 2400 t a (N.length-1) (2*capacity m k r) j l x := by
  have := c.order
  have z : k*t ≤ m+1 := by
    rw [Nat.mul_comm];exact (Nat.mul_le_mul_right k (by omega : t ≤ d)).trans c.low
  exact c.scale.suitable dp (by omega) (by omega) z hd b e f
end CycleLengths.Shorten
