import CycleLengths.StopRule
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}

open Arrangement
variable {S D₀ Z P V W₀ : Row} {s : Stock} {r t δ u q₀ z : ℕ} {ε : ℚ}

variable {O : Row} {τ : ℕ → ℕ} {b₀ c₀ m₀ k₀ : ℕ}

structure Landing (n : ℕ) (T : Row) (f : ℕ → ℕ) (M P : Row) (d r k₀ m : ℕ)
    (L : List ℕ) (E : LinksSet) (O : Row) (τ : ℕ → ℕ) (z : ℕ) : Prop where
  path : Reroute (basePath n E) L
  arrows : E ⊆ arrowsE T f
  centers : M ⊆ L.toFinset
  len : L.length=m+1
  near : n+1 ≤ 4*(m+1)
  save : m+z ≤ n
  extra : d*(n-(m+z)) ≤ n+1
  size : d*#E ≤ 5*(n+1)
  pay : d*(#T+#P) ≤ d*(score O P L+2*z)+4*(n+1)
  early : z ≤ 2*#((basePath n (arrowsE T f)).savings ∩ range z)+2*((n+1)/d)
  fit : Arrows (m+1) O τ
  cap : ∀ i, #(heads O τ {i}) ≤ r
  skip : Skips O τ
  link : ∀ i ∈ O, edge (entry L i) (entry L (τ i)) ∈ arrowsE T f
  pack : Packed (m+1) O τ (placed L M) d r k₀

lemma Packed.land (p : Packed (n+1) T f M d r k₀)
    (ar : Arrows (n+1) T f) (cap : ∀ i, #(heads T f {i}) ≤ r)
    (sk : Skips T f) (fit : M ⊆ range (n+1)) (l : P ⊆ range (n+1)) :
    Landing n T f M P d r k₀ n (block 0 n) ∅ T f 0 := by
  have mem {x} (h : x ∈ range (n+1)) : x ∈ block 0 n :=
    (block_mem (Nat.zero_le _)).mpr ⟨Nat.zero_le _,Nat.le_of_lt_succ (mem_range.mp h)⟩
  have get {x} (h : x ∈ range (n+1)) : entry (block 0 n) x=x := by
    simpa only [pos_block (Nat.le_of_lt_succ (mem_range.mp h))] using read_pos (mem h)
  refine ⟨initial_route n _,empty_subset _,fun _ h => List.mem_toFinset.mpr (mem (fit h)),
    by rw [block_length];omega,by omega,by omega,by simp,by simp,?_,by omega,ar,cap,sk,?_,?_⟩
  · have a : P ⊆ (block 0 n).toFinset := fun _ h => List.mem_toFinset.mpr (mem (l h))
    rw [score,inter_eq_left.mpr a];simp
  · intro i h
    rw [get (ar.sub h),get (mem_range.mpr (ar.fit _ h))]
    exact mem_image_of_mem (arrow f) h
  exact p.sub (by
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rwa [pos_block (Nat.le_of_lt_succ (mem_range.mp (fit hi)))]) le_rfl

lemma Journey.cost_bound (j : Journey n T f M P s (1/(d:ℚ)) t δ L E S z) (dt : d ≤ t)
    (v : Sound n T f M s) (hd : 0<d) (a : d*width T f s.used ≤ n+1)
    (b : d*#s.allowed ≤ n+1) :
    d*#E ≤ 5*(n+1) ∧ d*(#T+#P) ≤ d*(score (placed L S) P L+2*z)+4*(n+1) := by
  have le : z ≤ n+1 := by have := v.path.size;have := j.length;omega
  have a₀ := Nat.mul_le_mul_right (#E-#s.allowed) dt
  rw [Nat.mul_sub,Nat.mul_sub] at a₀
  refine ⟨by have := j.size;omega,?_⟩
  have eq : score (placed L S) P L=score S P L := by
    rw [score,score,placed_count j.state.live.tail]
  rw [eq]
  have dp : (0:ℚ)<d := by exact_mod_cast hd
  have e : (d:ℚ)*(1/d)=1 := by rw [one_div,mul_inv_cancel₀ dp.ne']
  have c := mul_le_mul_of_nonneg_left j.pay dp.le
  have u : (d:ℚ)*(#T+#P) ≤ d*(score S P L+2*(z:ℚ))+4*((n:ℚ)+1) := by
    have g : (d:ℚ)*width T f s.used ≤ n+1 := by exact_mod_cast a
    have h : (d:ℚ)*#s.allowed ≤ n+1 := by exact_mod_cast b
    have y : (z:ℚ) ≤ n+1 := by exact_mod_cast le
    linarith [congrArg (· * (z:ℚ)) e]
  exact_mod_cast u

lemma Journey.early (j : Journey n T f M P s ε t δ L E S z)
    (v : Sound n T f M s) (hd : 0<d) (a : d*width T f s.used ≤ n+1)
    (b : Smooth s.sums d δ) :
    z ≤ 2*#((basePath n (arrowsE T f)).savings ∩ range z)+2*((n+1)/d) := by
  obtain ⟨W,w,h⟩ := j.stops
  have l : z ≤ n := by
    have := v.path.size;have := j.length;have := j.state.path.strip.long;omega
  have e := longer_paths w b hd (fun _ m => (v.bound m).1) (le_refl z) l (k:=0) le_rfl h
  rw [Nat.mul_comm] at a
  have := (Nat.le_div_iff_mul_le hd).mpr a
  have : n/d ≤ (n+1)/d := Nat.div_le_div_right (Nat.le_succ n)
  omega
end CycleLengths.Shorten
