import CycleLengths.StockMesh
namespace CycleLengths.Shorten
open Finset Mesh
variable {V : Type*} {G : SimpleGraph V} {n i j w k m r p q d c b K J : ℕ}
    {P : Segment G n} {s t : Stock} {T M H S W D F A B Z : Row} {f : ℕ → ℕ}

lemma Smooth.shorten (v : Smooth S d K) (l : J ≤ K) : Smooth S d J :=
  ⟨v.1,fun _ e => v.2 _ (e.trans l)⟩

lemma Smooth.both (v : Smooth S d K) (l : j ≤ K) :
    d*dist S (2*j) 0 ≤ #S ∧ d*dist S 0 (2*j) ≤ #S := by
  rw [dist_symm S 0,dist_zero]
  exact ⟨v.2 _ l,v.2 _ l⟩

def Reservoir (n : ℕ) (Z : Row) (f : ℕ → ℕ) (M : Row) (d K : ℕ) :=
  ∃ i ≤ K, ∃ s, Built n Z f M i s ∧ d*width Z f s.used ≤ n+1 ∧
    n+1 ≤ K*#s.sums ∧ Smooth s.sums d (unitWidth (2*(n+1)) K)

lemma close_stock (v : MeshBound d (m+6*(rounds d c+1)) (d*(rounds d c+1)) J)
    (b : J*(r+1) ≤ n+1) (m' : Arrows (n+1) Z f) (dp : 0<d)
    (cap : ∀ i, #(heads Z f {i}) ≤ r) (a : Wired (basePath n (arrowsE Z f)) Z f)
    (e : #M ≤ m) (no : ¬Packed (n+1) Z f M d r J) (big : tax J d * (10*(r+1)) ≤ 2*(n+1))
    (init : Progress n Z f M d c 0 s) (start : n+1 ≤ c*#s.sums)
    (jp : 0<J) (up : J ≤ K) (ck : c ≤ K) (time : rounds d c+1 ≤ K) :
    Reservoir n Z f M d K := by
  have pos : 0 < c*#s.sums := (Nat.succ_pos _).trans_le start
  have size := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  have step (i) (l : i < rounds d c) (t) (u : Progress n Z f M d c i t) :=
    further_stock v b m' cap a e no big l u
  obtain ⟨i,l,t,u,z,h⟩ := smooth_growth (R:=Stock.sums) (P:=Progress n Z f M d c)
    (k:=48*d) (d:=d) init size start (fun _ _ _ q => q.1.sound.cap) step (by omega) dp
  exact ⟨i+1,(Nat.succ_le_succ l).trans time,t,u.1,u.bound l,start.trans (Nat.mul_le_mul ck z),
    h.shorten (unit_decreases jp up _)⟩

/-- Uniform quantitative form of the triple lemma. In the second alternative
the inductive object Built records all triples, the actual path at each step,
the independent sets of choices and the four-chord defaults. -/
theorem lemma3_11 (d m : ℕ) (dp : 0<d) :
    ∃ K : ℕ, 0<K ∧ ∀ n r : ℕ, K*(r+1) ≤ n+1 →
      ∀ Z f M, Arrows (n+1) Z f → (∀ i ∈ Z, i ≠ f i) → (∀ i, #(heads Z f {i}) ≤ r) → #M ≤ m →
      Packed (n+1) Z f M d r K ∨ Reservoir n Z f M d K := by
  obtain ⟨L,_,one⟩ := mesh_bound d m d dp dp
  let c := starter L d
  let u := rounds d c+1
  obtain ⟨J,jp,two⟩ := mesh_bound d (m+6*u) (d*u) dp (Nat.mul_pos dp (Nat.succ_pos _))
  let K := L+J+10*tax J d+c+u
  have jl : J ≤ K := by unfold K;omega
  have ll : L ≤ K := by unfold K;omega
  have tl : 10*tax J d ≤ K := by unfold K;omega
  refine ⟨K,by omega,?_⟩
  intro n r size Z f M a ne cap e
  by_cases ok : Packed (n+1) Z f M d r K
  · exact .inl ok
  have no {k} (h : k ≤ K) : ¬ Packed (n+1) Z f M d r k :=
    fun w => ok (w.sub (Subset.refl _) h)
  have le {k} (h : k ≤ K) := (Nat.mul_le_mul_right (r+1) h).trans size
  have wired : Wired (basePath n (arrowsE Z f)) Z f :=
    fun _ hi => ⟨ne _ hi,.inr (mem_image_of_mem (arrow f) hi)⟩
  obtain ⟨s,g,y⟩ := first_stock one (le ll) a cap wired e (no ll)
  have big : tax J d * (10*(r+1)) ≤ 2*(n+1) := by linarith [le tl]
  exact .inr (close_stock (c:=c) two (le jl) a dp cap wired e (no jl) big g y jp jl
    (by unfold K;omega) (by change u ≤ K;unfold K;omega))

theorem Reservoir.apply (v : Reservoir n Z f M d K) (w : Wired P Z f) :
    ∃ s : Stock, Sound n Z f M s ∧ #s.allowed ≤ 4*K ∧ #s.marks ≤ #M+6*K ∧
      d*width Z f s.used ≤ n+1 ∧ n+1 ≤ K*#s.sums ∧ Smooth s.sums d (unitWidth (2*(n+1)) K) ∧
      Reroute P s.row ∧ Choices P s.used s.row s.sums := by
  obtain ⟨i,h,s,z,p,y,q⟩ := v
  have := z.size
  have r := z.sound
  exact ⟨s,r,by omega,by omega,p,y,q,(r.path.enlarge r.arrows).real w,r.choices.real w⟩
end CycleLengths.Shorten
