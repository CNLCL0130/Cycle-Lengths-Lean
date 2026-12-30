import CycleLengths.Weights
namespace CycleLengths
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n p j : ℕ} {A : Finset Arc}

def startAt (n p : ℕ) (i : Arc) := shift n p (src i)
def window (n p a b : ℕ) (A : Finset Arc) :=
  A.filter fun i => a ≤ startAt n p i ∧ startAt n p i+3 ≤ b

lemma shift_undo {s : ℕ} (hp : p<n) (hs : s<n) : rot n p (shift n p s) = s := by
  simpa only [Nat.add_zero,rot,Nat.mod_eq_of_lt hs] using rot_shift hp s 0

lemma window_count (hp : p<n) (hj : j≤n) (hs : ∀ i ∈ A, src i < n)
    (u : ∀ i ∈ A, wt i = 1) :
    #A ≤ #(window n p 0 j A) + #(window n p j n A) + 4 := by
  let D := window n p 0 j A ∪ window n p j n A
  have sd : D ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have loss : #(A \ D) ≤ #(Ico (j-2) j ∪ Ico (n-2) n) := by
    apply card_le_card_of_injOn (startAt n p)
    · intro i hi
      obtain ⟨_,e⟩ := mem_sdiff.mp hi
      have f : startAt n p i < n := Nat.mod_lt _ (by omega)
      have g := (mem_sdiff.mp hi).1
      simp only [D,window,mem_union,mem_filter,g,true_and] at e
      rw [mem_union,mem_Ico,mem_Ico]
      omega
    intro i hi k hk eq
    have is := (mem_sdiff.mp hi).1
    have ks := (mem_sdiff.mp hk).1
    have t : src i = src k := by
      rw [← shift_undo hp (hs i is),← shift_undo hp (hs k ks)]
      exact congrArg (rot n p) eq
    exact Prod.ext t ((u i is).trans (u k ks).symm)
  have q := loss.trans (card_union_le _ _)
  rw [Nat.card_Ico,Nat.card_Ico] at q
  have := card_sdiff_add_card_eq_card sd
  have c : #D ≤ _ := card_union_le _ _
  omega

lemma line_units (A : Finset Arc) (l : Arc → ℕ) (a b : ℕ) (_ab : a ≤ b)
    (bd : ∀ i ∈ A, a ≤ l i ∧ l i + 3 ≤ b)
    (pa : Pack l (fun i => l i + 3) A) : 3 * #A ≤ b-a := by
  let f := fun i => Ico (l i) (l i+3)
  have dis : (A : Set Arc).PairwiseDisjoint f := by
    intro i hi k hk ne
    have h := pa i hi k hk ne
    dsimp at h
    apply disjoint_left.mpr
    intro t ht hs
    have := mem_Ico.mp ht
    have := mem_Ico.mp hs
    omega
  have sub : A.biUnion f ⊆ Ico a b := by
    intro t ht
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ht
    have := mem_Ico.mp h
    have := bd i hi
    rw [mem_Ico];omega
  have g := card_le_card sub
  have c : ∀ i ∈ A, #(f i) = 3 := by intros; simp [f]
  rw [card_biUnion dis, sum_congr rfl c,sum_const,smul_eq_mul,Nat.card_Ico] at g
  rwa [Nat.mul_comm]

namespace RingOrder
variable (C : RingOrder G n)

def Many (A : Finset Arc) := Packing n A ∧ ∀ i ∈ A, C.Valid i ∧ wt i = 1

lemma unit_window [Fintype V] {a b : ℕ} (hp : p<n) (ha : C.Many A)
    (hab : a+2 ≤ b) (h3 : b-a ≠ 3) (edge : G.Adj (C.atP p a) (C.atP p b))
    (inj : ∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b → C.atP p i = C.atP p j → i=j) :
    3 * #(window n p a b A) ≤ b-a ∧ ladder (b-a+1) #(window n p a b A) ⊆ spectrum G := by
  let L := startAt n p
  let D := window n p a b A
  have bd : ∀ i ∈ D, a ≤ L i ∧ L i+3 ≤ b := fun i hi => (mem_filter.mp hi).2
  have sub : D ⊆ A := filter_subset _ _
  have pa : Pack L (fun i => L i+3) D := by
    intro i hi j hj ne
    have h := unroll_pack hp ha.1 i (sub hi) j (sub hj) ne
    dsimp only at h
    rw [(ha.2 i (sub hi)).2,(ha.2 j (sub hj)).2,Nat.add_assoc,Nat.add_assoc] at h
    exact h
  have size := line_units D L a b (by omega) bd pa
  refine ⟨size,?_⟩
  intro z hz
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  have kD : k ≤ #D := Nat.le_of_lt_succ (mem_range.mp hk)
  obtain ⟨T,st,eq⟩ := exists_subset_card_eq kD
  have ch : ∀ i ∈ T, G.Adj (C.atP p (L i)) (C.atP p (L i+3)) := by
    intro i hi
    obtain ⟨⟨h,_,_,c⟩,e⟩ := ha.2 i (sub (st hi))
    rw [e] at c
    unfold L startAt atP
    rw [shift_undo hp h,rot_shift hp]
    exact c
  obtain ⟨m,hm,q⟩ := Route.replace T L (fun i => L i+3) (fun _ => 1)
    (show a ≤ b by omega) (fun i _ _ => C.along p i) (fun i hi => bd i (st hi))
    (by intros;rfl) ch (fun i hi j hj => pa i (st hi) j (st hj))
  rw [sum_const,smul_eq_mul,Nat.mul_one,eq] at hm
  obtain ⟨path,hpath,hk',_⟩ := q.toPath inj
  rw [mem_spectrum,show b-a+1-2*k = path.length+1 by omega]
  exact close hpath edge (by omega)

end RingOrder

def ceil6 (n : ℕ) := (n+5)/6
lemma ceil6_spec (n : ℕ) : n ≤ 6 * ceil6 n ∧ 6 * ceil6 n ≤ n+5 := by unfold ceil6;omega

/-- The two shortened arcs force oddness and a small span. -/
theorem chord_arithmetic {m a b : ℕ} (hn : 100000 ≤ n)
    (hm : m ≤ ceil6 n) (hm' : ceil6 n ≤ m + n / 100000)
    (hj : 2 ≤ j) (hj' : 2*j ≤ n) (cover : m ≤ a+b+4)
    (ha : 3*a ≤ j-0) (hb : 3*b ≤ n-j)
    {T : Finset ℕ} (upper : #T ≤ ceil6 n + 2) (lo : ladder n m ⊆ T)
    (left : ladder (j-0+1) a ⊆ T) (right : ladder (n-j+1) b ⊆ T) :
    ∃ w, j=2*w+1 ∧ 0<w ∧ w ≤ n/10000 := by
  have hc := ceil6_spec n
  let R := ceil6 n + 1 - m
  have hr : #T ≤ m+1+R := by unfold R;omega
  have hr' : R ≤ n/100000 + 1 := by unfold R;omega
  have diff := ladder_extra (n := n) (m := m) (by omega) lo hr left (by
    apply disjoint_left.mpr
    intro t h k
    have := ladder_range h
    have := ladder_range k
    omega)
  rw [ladder_card (by omega)] at diff
  have br : R ≤ b := by omega
  let U := (Icc (b-R) b).image (fun i => n-j+1-2*i)
  have sub : U ⊆ T := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have := mem_Icc.mp hi
    exact right (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
  have big : R < #U := by
    unfold U
    rw [card_image_of_injOn,Nat.card_Icc]
    · omega
    intro i hi k hk e
    have := mem_Icc.mp hi
    have := mem_Icc.mp hk
    dsimp at e
    omega
  have exist : ∃ t ∈ U, t ∈ ladder n m := by
    by_contra! bad
    exact (not_le_of_gt big) (ladder_extra (by omega) lo hr sub
      (disjoint_left.mpr fun _ h => bad _ h))
  obtain ⟨t,hu,ht⟩ := exist
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨k,hk,eq⟩ := mem_image.mp ht
  have := mem_Icc.mp hi
  rw [mem_range] at hk
  exact ⟨k-i,by omega,by omega,by omega⟩

namespace RingOrder
theorem short_chord [Fintype V] (C : RingOrder G n) (hn : 100000 ≤ n)
    (ha : C.Many A) (hm : #A ≤ ceil6 n) (hm' : ceil6 n ≤ #A+n/100000)
    (upper : #(spectrum G) ≤ ceil6 n + 2) (hp : p<n)
    (hj : 2 ≤ j) (hj' : 2*j ≤ n) (ch : C.Chord p j) :
    ∃ w, j=2*w+1 ∧ 0<w ∧ w ≤ n/10000 := by
  by_cases t : j=3
  · exact ⟨1,t,by decide,by omega⟩
  have v := fun i hi => (ha.2 i hi).1
  have u := fun i hi => (ha.2 i hi).2
  have lo := C.ladder_subset (by omega) v ha.1 (fun i hi => by rw [u i hi];omega)
  rw [W,all_ones wt A u] at lo
  have c : G.Adj (C.atP p 0) (C.atP p j) := by
    simpa only [atP,rot,Nat.add_zero,Nat.mod_eq_of_lt hp] using
      (show G.Adj (C.v p) (C.atP p j) from ch)
  obtain ⟨ha',left⟩ := C.unit_window hp ha (a:=0) (by omega) (by omega) c
    (fun i k _ h _ g => C.distinct hp (by omega) (by omega))
  have c' : G.Adj (C.atP p j) (C.atP p n) := by rw [← C.periodic];exact c.symm
  obtain ⟨hb,right⟩ := C.unit_window hp ha (by omega : j+2 ≤ n) (by omega) c'
    (fun i k l h r g => C.inject_tail hp (by omega) h (by omega) g)
  exact chord_arithmetic hn hm hm' hj hj' (window_count hp (by omega : j ≤ n)
    (fun i hi => (v i hi).1) u) ha' hb upper lo left right
end RingOrder
end CycleLengths
