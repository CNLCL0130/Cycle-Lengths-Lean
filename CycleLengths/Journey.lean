import CycleLengths.Current
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}

open Arrangement
variable {S D₀ Z P V W₀ : Row} {s : Stock} {r t δ u q₀ z : ℕ} {ε : ℚ}


structure Journey (n : ℕ) (T : Row) (f : ℕ → ℕ) (M P : Row) (s : Stock)
    (ε : ℚ) (t δ : ℕ) (L : List ℕ) (E : LinksSet) (S : Row) (z : ℕ) : Prop where
  state : Current n T f M s.used (halo s) s.sums L E S z
  length : L.length+z=s.row.length
  cap : 2*z ≤ n+1+2*δ
  size : t*#E ≤ t*#s.allowed+4*z
  pay : (#T:ℚ)+#P ≤ score S P L+(2+ε)*z+width T f s.used+2*#s.allowed
  stops : ∃ W, Steps W z δ ∧ ∀ a ∈ W, ∀ b ∈ s.sums, a+b ∈ (basePath n (arrowsE T f)).savings

lemma Sound.begin (v : Sound n T f M s) (ar : Arrows (n+1) T f)
    (fit : M ⊆ range (n+1)) (l : P ⊆ range (n+1)) (dis : Disjoint T P) (ε t δ) :
    Journey n T f M P s ε t δ s.row s.allowed (kept T f s.used s.allowed) 0 := by
  have good {i} (h : i ∈ range (n+1)) (e : i ∉ s.used) : i ∈ s.row :=
    v.intact.mem i (mem_range.mp h) e
  have k : P \ s.used ⊆ P ∩ s.row.toFinset :=
    fun _ m => mem_inter.mpr ⟨(mem_sdiff.mp m).1,List.mem_toFinset.mpr
      (good (l (mem_sdiff.mp m).1) (mem_sdiff.mp m).2)⟩
  have c : #T+#P ≤ score (kept T f s.used s.allowed) P s.row+width T f s.used+2*#s.allowed := by
    have a := vertex_cost dis f s.used s.allowed
    have b : enters T f s.used ⊆ heads T f s.used := fun _ m =>
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩
    have := card_le_card k
    have := card_le_card b
    unfold damage at a
    unfold score width
    omega
  refine ⟨⟨v.path,v.arrows,v.sealed,fun _ m => List.mem_toFinset.mpr
    (good (fit m) (disjoint_left.mp v.spare m)),filter_subset _ _,⟨?_,?_⟩,?_,?_,?_⟩,
    by omega,by omega,by omega,?_,⟨{0},Steps.base _,?_⟩⟩
  · intro i h
    exact good (ar.sub (mem_filter.mp h).1) (mem_filter.mp h).2.1
  · intro i h
    exact good (mem_range.mpr (ar.fit _ (mem_filter.mp h).1)) (mem_filter.mp h).2.2.1
  · exact fun _ h => ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
  · exact fun _ h => (mem_filter.mp h).2.2.2
  · simpa only [KeepsOptions,zero_add] using v.choices
  · rw [Nat.cast_zero,mul_zero,add_zero]
    exact_mod_cast c
  simp only [mem_singleton,forall_eq,zero_add]
  exact fun _ h => v.choices.realize h

lemma Journey.advance (j : Journey n T f M P s ε t δ L E S z)
    (sk : Skips T f) (dis : Disjoint T P) (sub : M ⊆ halo s)
    (limit : 2*z < n+1) (q : Exchange (L.length-1) (placed L S) (retarget L f)
      (placed L (halo s)) X)
    (cost : Cheap (placed L S) (retarget L f) ε t δ X 4) :
    ∃ N F Y, Journey n T f M P s ε t δ N F Y (z+#X) := by
  have l := j.state.path.strip.long
  obtain ⟨N,F,Y,u,v,w,x⟩ := j.state.exchange sk dis sub (by omega : L.length=L.length-1+1) q cost
  obtain ⟨a,b,_⟩ := cost
  obtain ⟨W,r,p⟩ := j.stops
  refine ⟨N,F,Y,u,by have := j.length;omega,by omega,?_,?_,_,r.more b,?_⟩
  · linarith [j.size,Nat.mul_le_mul_left t w]
  · push_cast;linarith [j.pay]
  intro i h y hy
  rcases mem_insert.mp h with rfl|e
  · exact j.state.options.real hy
  exact p i e y hy
end CycleLengths.Shorten
