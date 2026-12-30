import CycleLengths.BuildStock
namespace CycleLengths.Shorten
open Finset Mesh
variable {n i j w k m r p q d c b K J : ℕ} {s t : Stock} {T M H S W D F A B Z : Row}
    {f : ℕ → ℕ}

def Packed (N : ℕ) (Z : Row) (f : ℕ → ℕ) (M : Row) (d r K : ℕ) :=
  ∃ k ≤ K, BoxPacking Z (lowEnd Z f) (highEnd Z f) (M.image (location Z f)) (2*N) d r k

lemma Packed.sub (v : Packed n Z f S d r J) (s : M ⊆ S) (l : J ≤ K) : Packed n Z f M d r K := by
  obtain ⟨k,kl,lo,A,a,B,b,u,x,y,G,h,g,left,right⟩ := v
  exact ⟨k,kl.trans l,lo,A,a,B,b,u,x,y,G,h,g,fun _ i _ j e _ t =>
    left _ i _ j e _ (image_subset_image s t),fun _ i _ j e _ t =>
    right _ i _ j e _ (image_subset_image s t)⟩

def MeshBound (d m b K : ℕ) :=
  ∀ n r, K*(r+1) ≤ n+1 → ∀ Z f, Arrows (n+1) Z f → ∀ M s,
    Sound n Z f M s → #s.marks ≤ m → d*width Z f s.used ≤ n+1 →
    ¬Packed (n+1) Z f M d r K →
    ∃ p A B T, 0<p ∧ scaleEnd p d ≤ K ∧ ReadyAt s Z f p d r (n+1) A B T ∧
      unitWidth (2*(n+1)) p+r ≤ allowance (n+1) b

theorem mesh_bound (d m b : ℕ) (hd : 0<d) (hb : 0<b) : ∃ K, 0<K ∧ MeshBound d m b K := by
  obtain ⟨K,h,r⟩ := find_triples d m (100*b) hd
  refine ⟨K,h,?_⟩
  intro n rad big Z f u M s v small width no
  have bound : K*(2*rad+1) ≤ 2*(n+1) := by linarith
  have a : d*#(excluded Z f s.used) ≤ 2*(n+1) :=
    (Nat.mul_le_mul_left _ (excluded_size _ _ _)).trans (by omega)
  have e : #(s.marks.image (location Z f)) ≤ m := card_image_le.trans small
  rcases r _ _ (by omega) bound Z f u _ _ e a with alt|⟨p,l,y,z,A,B,T,t⟩
  · exact False.elim (no (Packed.sub (J:=K) alt v.fixed le_rfl))
  exact ⟨p,A,B,T,by omega,z,t,room_fits y ((Nat.mul_le_mul_right _ l).trans big) hb⟩

lemma first_stock (v : MeshBound d m d K) (b : K*(r+1) ≤ n+1) (m' : Arrows (n+1) Z f)
    (cap : ∀ i, #(heads Z f {i}) ≤ r) (a : Wired (basePath n (arrowsE Z f)) Z f)
    (e : #M ≤ m) (no : ¬Packed (n+1) Z f M d r K) :
    ∃ s, Progress n Z f M d (starter K d) 0 s ∧ n+1 ≤ starter K d * #s.sums := by
  have h := initial_sound n Z f M
  obtain ⟨p,A,B,T,l,up,q,small⟩ := v _ _ b Z f m' M _ h e (by simp [initial,width,heads]) no
  obtain ⟨t,H,act,size⟩ := q.first m' cap l up h a
  exact ⟨t,first_progress act small size⟩

lemma further_stock (v : MeshBound d (m+6*(rounds d c+1)) (d*(rounds d c+1)) K)
    (b : K*(r+1) ≤ n+1) (m' : Arrows (n+1) Z f)
    (cap : ∀ i, #(heads Z f {i}) ≤ r) (a : Wired (basePath n (arrowsE Z f)) Z f)
    (e : #M ≤ m) (no : ¬Packed (n+1) Z f M d r K) (big : tax K d * (10*(r+1)) ≤ 2*(n+1))
    (l : i < rounds d c) (u : Progress n Z f M d c i s) :
    Supplies Stock.sums (Progress n Z f M d c) (unitWidth (2*(n+1)) K) (48*d) i s := by
  have h := u.1.size
  obtain ⟨p,A,B,T,low,up,q,small⟩ := v _ _ b Z f m' M _ u.1.sound (by omega) (u.bound l.le) no
  exact u.supplies q m' cap low up a small big
end CycleLengths.Shorten
