import CycleLengths.Colour
import CycleLengths.Gain
namespace CycleLengths.Segment
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {P : Segment G n} {S : Finset Edge}

def ends (i : Edge) : Finset ℕ := {left i,right i}
def covered (S : Finset Edge) := #(S.biUnion ends)
noncomputable def nu (S : Finset Edge) := by
  classical
  exact (S.powerset.filter (fun A => Pack left right A ∧ ∀ i ∈ A, right i = left i + 3)).sup card
noncomputable def chords (P : Segment G n) := by
  classical
  exact ((range (n+1)) ×ˢ (range (n+1))).filter fun e => P.chord (left e) (right e)

lemma valid (i) (h : i ∈ P.chords) : P.chord (left i) (right i) := by
  classical
  exact (mem_filter.mp h).2

lemma mem_chords {e : Edge} : e ∈ P.chords ↔ P.chord (left e) (right e) := by
  classical
  refine ⟨valid _,fun h => ?_⟩
  obtain ⟨a,b,g⟩ := h
  unfold left right at *
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,a,b,g⟩

lemma ends_bound : covered S ≤ 2*#S := by
  have h := (card_biUnion_le (s := S) (t := ends)).trans
    (sum_le_sum (g := fun _ => 2) fun _ _ => card_le_two)
  simpa [covered,mul_comm] using h

lemma inside_bound (ok : ∀ i ∈ S, P.chord (left i) (right i)) :
    covered S ≤ #(S.biUnion (closedArc left right)) := by
  refine card_le_card (biUnion_mono ?_)
  intro i hi x hx
  have e := (ok i hi).1
  simp only [ends,mem_insert,mem_singleton] at hx
  rw [closedArc,mem_Icc]
  omega

lemma pack_saving (ok : ∀ i ∈ S, P.chord (left i) (right i)) (pa : Pack left right S) :
    (∑ i ∈ S, gain i) ∈ P.savings := by
  obtain ⟨k,hk,w⟩ := Route.replaceAny S left right gain (Nat.zero_le n) (v := P.v)
    (fun i _ hi => P.edge _ hi) (fun i hi => ⟨Nat.zero_le _,(ok i hi).2.1⟩)
    (fun i hi => by have := (ok i hi).1;unfold gain;omega) (fun i hi => (ok i hi).2.2) pa
  obtain ⟨path,hp,eq,hm⟩ := w.toPath (fun i j _ a _ b => P.inj i j a b)
  have f : P.Piece 0 n k (fun _ => True) := by
    refine ⟨path,hp,eq,?_⟩
    intro x hx
    obtain ⟨i,_,t,u⟩ := hm x hx
    exact ⟨i,t,trivial,u⟩
  exact f.save (by omega)

theorem quarter (ok : ∀ i ∈ S, P.chord (left i) (right i)) :
    covered S ≤ 4*P.longestSaving := by
  obtain ⟨T,s,p,h⟩ := any_cover S left right gain
    (fun i hi => by have := (ok i hi).1;unfold gain;omega)
    (fun i hi => by have := (ok i hi).1;unfold gain;omega)
  exact (inside_bound ok).trans (h.trans (Nat.mul_le_mul_left _
    (le_max (pack_saving (fun i hi => ok i (s hi)) p))))

theorem large_gcd (ok : ∀ i ∈ S, P.chord (left i) (right i)) (big : 2 < P.modulus) :
    covered S ≤ 4 * (P.longestSaving/P.modulus) ∧
      covered S ≤ 4 * (#P.savings-1) := by
  obtain ⟨A,s,nest,h⟩ := half_nested big ok
  obtain ⟨B,t,p,hi,Z,cz,hz⟩ := nested_pack (fun i e => ok i (s e)) nest
  have hb := le_max (pack_saving (fun i e => ok i (s (t e))) p)
  have a : #A ≤ P.longestSaving/P.modulus := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [Nat.mul_comm];exact hi.trans hb)
  have sub : Z ⊆ P.savings := by
    intro z h
    obtain ⟨_,T,u,pt,rfl⟩ := hz z h
    exact pack_saving (fun i e => ok i (s (u e))) pt
  have b := card_le_card sub
  have c := ends_bound (S := S)
  omega

lemma even_gcd (ok : ∀ i ∈ S, P.chord (left i) (right i)) (two : P.modulus=2) :
    covered S ≤ 6 * (P.longestSaving / P.modulus) ∧
      covered S ≤ 5 * (P.longestSaving / P.modulus) + nu S := by
  classical
  let f := fun i => gain i / 2
  have hw (i) (hi : i ∈ S) : right i = left i + 2*f i + 1 := by
    have h := dvd (single (ok i hi))
    rw [two] at h
    have := (ok i hi).1
    unfold f gain
    omega
  have pos (i) (hi : i ∈ S) : 0 < f i := by
    have := hw i hi
    have := (ok i hi).1
    omega
  obtain ⟨T,s,p,a⟩ := path_cover S left right f hw pos
  have eq : (∑ i ∈ T, gain i) = 2 * ∑ i ∈ T, f i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by have := hw i (s hi);unfold gain;omega
  have h := le_max (pack_saving (fun i hi => ok i (s hi)) p)
  rw [eq] at h
  have b : #(units f T) ≤ nu S := by
    have e : units f T ⊆ T := filter_subset _ _
    unfold nu
    apply le_sup (b := units f T)
    exact mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans e s),
      (fun i hi j hj => p i (e hi) j (e hj)), fun i hi => by
        have := hw i (s (e hi))
        have : f i = 1 := (mem_filter.mp hi).2
        omega⟩
  have u := unit_bound (S := T) (w := f) (fun i hi => pos i (s hi))
  have c := (inside_bound ok).trans a.1
  rw [two]
  omega

/-- Lemma 3.4. The ratios are exact integers since the gcd divides the maximum. -/
theorem lemma3_4 (P : Segment G n) (hk : 0 < covered P.chords) :
    0 < P.modulus ∧ P.modulus ∣ P.longestSaving ∧
    covered P.chords ≤ 6 * (P.longestSaving/P.modulus) ∧
    covered P.chords ≤ 5 * (P.longestSaving/P.modulus) + nu P.chords ∧
    (P.modulus ≠ 2 → covered P.chords ≤ 4 * (P.longestSaving/P.modulus)) := by
  have h := quarter (P := P) (S := P.chords) (fun _ hi => valid _ hi)
  have dvd' : P.modulus ∣ P.longestSaving := by
    have e := max'_mem _ (show P.savings.Nonempty from ⟨0,P.zero⟩)
    have eq : P.longestSaving = P.savings.max' ⟨0,P.zero⟩ :=
      Nat.le_antisymm (Finset.sup_le (f := id) (fun i hi => le_max' P.savings i hi)) (le_max e)
    rw [eq];exact dvd e
  have pp : 0 < P.modulus := by
    by_contra! z
    rw [Nat.le_antisymm z (Nat.zero_le _),zero_dvd_iff] at dvd'
    omega
  refine ⟨pp,dvd',?_⟩
  by_cases one : P.modulus=1
  · rw [one,Nat.div_one];omega
  by_cases two : P.modulus=2
  · have := even_gcd (S := P.chords) (fun _ hi => valid _ hi) two
    exact ⟨this.1,this.2,fun e => (e two).elim⟩
  have := (large_gcd (P := P) (S := P.chords) (fun _ hi => valid _ hi) (by omega)).1
  omega
end CycleLengths.Segment
