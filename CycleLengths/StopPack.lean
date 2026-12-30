import CycleLengths.Landing
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}

open Arrangement
variable {S D₀ Z P V W₀ : Row} {s : Stock} {r t δ u q₀ z : ℕ} {ε : ℚ}

variable {O : Row} {τ : ℕ → ℕ} {b₀ c₀ m₀ k₀ : ℕ}

def StopsPack (ε : ℚ) (d J m₀ k₀ : ℕ) :=
  ∀ n r x m : ℕ, k₀*(r+1+x) ≤ n+1 → n+1 ≤ J*m →
    ∀ T f M, Arrows (n+1) T f → (∀ i, #(heads T f {i}) ≤ r) → #M ≤ m₀ →
      Stalled n T f M ε x m → Packed (n+1) T f M d r k₀

lemma Journey.land (j : Journey n T f M P s (1/(d:ℚ)) t δ L E S z)
    (v : Sound n T f M s) (hd : 8 ≤ d) (dt : d ≤ t) (a : d*width T f s.used ≤ n+1)
    (b : d*#s.allowed ≤ n+1) (smooth : Smooth s.sums d δ)
    (small : 8*δ ≤ n+1) (large : n+1 ≤ b₀*δ)
    (cap : ∀ i, #(heads T f {i}) ≤ r) (sk : Skips T f)
    (st : Stalled (L.length-1) (placed L S) (retarget L f) (placed L (halo s)) (1/(d:ℚ)) t δ)
    (test : StopsPack (1/(d:ℚ)) d b₀ m₀ c₀)
    (size : 4*c₀*(r+1+t) ≤ n+1) (marks : #(halo s) ≤ m₀) (up : c₀ ≤ k₀) :
    Landing n T f M P d r k₀ (L.length-1) L E (placed L S) (retarget L f) z := by
  have c := j.state
  have h := c.path.strip.long
  obtain ⟨g,l,e⟩ := j.bounds v hd a small
  have r' := c.live.capacity c.sub cap
  have ar := c.live.arrows
  rw [show L.length=L.length-1+1 by omega] at ar
  obtain ⟨s₀,p⟩ := j.cost_bound dt v (by omega) a b
  refine ⟨c.path,c.arrows,c.centers,by omega,by omega,by omega,?_,s₀,p,
    j.early v (by omega) a smooth,ar,r',c.live.skips c.path c.sub sk c.free,?_,?_⟩
  · rwa [show n-(L.length-1+z)=n+1-(L.length+z) by omega]
  · intro i hi
    obtain ⟨x,y,rfl⟩ := mem_image.mp hi
    rw [c.live.atTail y,read_pos (c.live.tail _ y),read_pos (c.live.head _ y)]
    exact mem_image_of_mem (arrow f) (c.sub y)
  rw [mul_assoc] at size
  exact (test _ _ _ _ (by omega) (by omega) _ _ _ ar r' (card_image_le.trans marks) st).sub
    (image_subset_image (v.fixed.trans (halo_sub s))) up

lemma root_room (a : (16*c₀+d)^2 ≤ n+1) (b : 8*c₀*(r+1) ≤ n+1) (dc : 0<d) :
    d ≤ (n+1).sqrt+1 ∧ 4*c₀*(r+1+((n+1).sqrt+1)) ≤ n+1 := by
  have p := Nat.le_sqrt'.mpr a
  have l := (Nat.mul_le_mul_right (n+1).sqrt (show 16*c₀ ≤ (n+1).sqrt by omega)).trans
    (Nat.sqrt_le (n+1))
  have u := Nat.mul_le_mul_left c₀ (show 1 ≤ (n+1).sqrt by omega)
  exact ⟨by omega,by linarith⟩

theorem landing_exists (d m₀ : ℕ) (hd : 8 ≤ d) :
    ∃ k₀ ≥ m₀+1, ∀ n r : ℕ, k₀*(r+1) ≤ n+1 → ∀ T f M P,
      Arrows (n+1) T f → (∀ i, #(heads T f {i}) ≤ r) → Skips T f →
      M ⊆ range (n+1) → #M ≤ m₀ → P ⊆ range (n+1) → Disjoint T P →
      ∃ m L E O τ z, Landing n T f M P d r k₀ m L E O τ z := by
  have dp : 0<d := by omega
  have u : (1:ℚ) ≤ d := by exact_mod_cast dp
  have ep : (0:ℚ)<1/d := one_div_pos.mpr (by linarith)
  obtain ⟨a,ap,first⟩ := lemma3_11 d m₀ dp
  let J := a+16
  obtain ⟨c,_,last⟩ := lemma3_10 ep ((div_le_iff₀ (by linarith : (0:ℚ)<d)).mpr (by linarith)) d J (3*m₀+26*a)
  let K := m₀+1+J+d*(4*a)+(16*c+d)^2+8*c
  refine ⟨K,by unfold K;omega,?_⟩
  intro n r size T f M P ar cap sk fit marks sub dis
  have high := (Nat.le_mul_of_pos_right K (Nat.succ_pos r)).trans size
  have le {x} (g : x ≤ K) := (Nat.mul_le_mul_right (r+1) g).trans size
  have al : a ≤ K := by unfold K J;omega
  have neq : ∀ i ∈ T, i ≠ f i := fun i h => by have := sk _ h;omega
  rcases first n r (le al) T f M ar neq cap marks with p|q
  · exact ⟨_,_,_,_,_,_,(p.sub (Subset.refl _) al).land ar cap sk fit sub⟩
  have wired : Wired (basePath n (arrowsE T f)) T f :=
    fun _ hi => ⟨neq _ hi,.inr (mem_image_of_mem (arrow f) hi)⟩
  obtain ⟨s,v,b,y,w,_,smooth,_⟩ := q.apply wired
  have aj : a ≤ J := by unfold J;omega
  have big : 16 ≤ J := by unfold J;omega
  have jl : J ≤ n+1 := (by unfold K;omega : J ≤ K).trans high
  let δ := unitWidth (n+1) J
  have small : 8*δ ≤ n+1 := by
    have := (Nat.mul_le_mul_right δ big).trans (unit_small (by omega) jl)
    omega
  have scale : δ ≤ unitWidth (2*(n+1)) a := (unit_decreases ap aj _).trans
    (Nat.succ_le_succ (Nat.div_le_div_right (by omega)))
  have cnt : d*#s.allowed ≤ n+1 := (Nat.mul_le_mul_left d b).trans
    ((by unfold K;omega : d*(4*a) ≤ K).trans high)
  obtain ⟨dt,t⟩ := root_room ((by unfold K;omega : (16*c+d)^2 ≤ K).trans high)
    (le (by unfold K;omega : 8*c ≤ K)) dp
  obtain ⟨L,E,S,z,j,st⟩ := v.stop ar fit sub dis sk ep.le (Nat.succ_pos (n+1).sqrt) δ
  have h := halo_size s
  exact ⟨_,_,_,_,_,_,j.land v hd dt w cnt (smooth.shorten scale) small (unit_large (by omega : 0<J))
    cap sk st last t (by omega) (by unfold K;omega : c ≤ K)⟩
end CycleLengths.Shorten
