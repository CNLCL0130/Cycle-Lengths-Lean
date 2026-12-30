import CycleLengths.ThinBoxes
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι κ : Type*} {S A : Finset ι} {X Y : ι → ℕ} {r : ℕ} {C : ι → κ}
  {D : Row} {O : κ → Bool} {o : Bool} {i j : ι}

noncomputable def used (S : Finset ι) (X : ι → ℕ) (D : Row) : Row := by
  classical
  exact D.filter (Divides S X)

lemma used_lt (hi : i ∈ S) (hj : j ∈ S) :
    level (used S X D) (X i)<level (used S X D) (X j) ↔ level D (X i)<level D (X j) := by
  classical
  rw [level_lt,level_lt]
  constructor
  · rintro ⟨t,ht,g⟩
    exact ⟨t,(mem_filter.mp ht).1,g⟩
  rintro ⟨t,ht,g⟩
  exact ⟨t,mem_filter.mpr ⟨ht,i,hi,j,hj,g⟩,g⟩

lemma used_le (hi : i ∈ S) (hj : j ∈ S) :
    level (used S X D) (X i) ≤ level (used S X D) (X j) ↔ level D (X i) ≤ level D (X j) := by
  rw [← not_lt,← not_lt,used_lt hj hi]

def part [DecidableEq κ] (S : Finset ι) (C : ι → κ) (c : κ) := S.filter fun i => C i=c

lemma SingleAt.sub [DecidableEq κ] (h : SingleAt S C X D) (s : A ⊆ S) : SingleAt A C X D := by
  have v (t) (i : ι) (d : Divides (cluster A C i) X t) : Divides (cluster S C i) X t := by
    have a : cluster A C i ⊆ cluster S C i :=
      fun _ p => mem_filter.mpr ⟨s (mem_filter.mp p).1,(mem_filter.mp p).2⟩
    obtain ⟨x,hx,y,hy,g⟩ := d
    exact ⟨x,a hx,y,a hy,g⟩
  exact fun _ ht _ hi _ hj l m => h _ ht _ (s hi) _ (s hj) (v _ _ l) (v _ _ m)

lemma used_count [DecidableEq κ] (h : SingleAt S C X D) (K : Finset κ) :
    ∑ c ∈ K, #(used (part S C c) X D) ≤ #D := by
  classical
  let H := fun c => used (part S C c) X D
  have t (c) (u) (m : u ∈ H c) :
      ∃ i ∈ S, C i=c ∧ Divides (cluster S C i) X u := by
    have w := (mem_filter.mp m).2
    obtain ⟨i,hi,_⟩ := w
    obtain ⟨p,q⟩ := mem_filter.mp hi
    refine ⟨i,p,q,?_⟩
    simpa only [cluster,q,part] using (mem_filter.mp m).2
  have dis : (K:Set κ).PairwiseDisjoint H := by
    intro c _ e _ ce
    refine disjoint_left.mpr ?_
    intro u hu he
    obtain ⟨i,hi,rfl,p⟩ := t c u hu
    obtain ⟨j,hj,rfl,q⟩ := t e u he
    exact ce (h _ (mem_filter.mp hu).1 i hi j hj p q)
  rw [← card_biUnion dis]
  apply card_le_card
  intro u hu
  obtain ⟨_,_,m⟩ := mem_biUnion.mp hu
  exact (mem_filter.mp m).1

lemma image_compare {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset ι) (f : ι → α) (g : ι → β)
    (h : ∀ i ∈ S, ∀ j ∈ S, g i=g j → f i=f j) :
    #(S.image f) ≤ #(S.image g) := by
  classical
  have t (a) (ha : a ∈ S.image f) := mem_image.mp ha
  by_cases ne : Nonempty ι
  · letI := Classical.inhabited_of_nonempty ne
    choose! w m p using t
    apply card_le_card_of_injOn (fun a => g (w a)) (fun _ ha => mem_image_of_mem _ (m _ ha))
    intro a ha b hb eq
    exact (p _ ha).symm.trans ((h _ (m _ ha) _ (m _ hb) eq).trans (p _ hb))
  have e : S=∅ := by ext x;exact False.elim (ne ⟨x⟩)
  simp [e]

def square (C : ι → κ) (X Y : ι → ℕ) (D : Row) (i : ι) :=
  (C i,level D (X i),level D (Y i))

lemma level_le (D : Row) (x : ℕ) : level D x ≤ #D := card_le_card (filter_subset _ _)

lemma local_squares [DecidableEq κ] (h : Split S C X Y O D r) (c : κ) :
    let T := part S C c
    #(T.image (square C X Y D)) ≤ #(used T X D)+#(used T Y D)+1 := by
  intro T
  let E := used T X D
  let F := used T Y D
  let g := fun i => level E (X i)+(if O c then level F (Y i) else #F-level F (Y i))
  have up (i) : g i ≤ #E+#F := by
    have := level_le E (X i)
    have := level_le F (Y i)
    unfold g;split <;> omega
  have inc (i) (hi : i ∈ T) (j) (hj : j ∈ T) (lt : level D (X i)<level D (X j)) :
      g i < g j := by
    obtain ⟨a,e⟩ := mem_filter.mp hi
    obtain ⟨b,f⟩ := mem_filter.mp hj
    have z := align_levels h a b (e.trans f.symm) lt
    rw [e] at z
    have p : level E (X i)<level E (X j) := (used_lt hi hj).mpr lt
    have u := level_le F (Y i)
    have w := level_le F (Y j)
    unfold g
    split <;> rename_i q
    · rw [if_pos q] at z
      have v : level F (Y i) ≤ level F (Y j) := (used_le hi hj).mpr z
      omega
    rw [if_neg q] at z
    have v : level F (Y j) ≤ level F (Y i) := (used_le hj hi).mpr z
    omega
  refine (image_compare T _ g ?_).trans ?_
  · intro i hi j hj eq
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    have u : level D (X i)=level D (X j) := by
      have := inc i hi j hj
      have := inc j hj i hi
      omega
    have t : level E (X i)=level E (X j) :=
      le_antisymm ((used_le hi hj).mpr u.le) ((used_le hj hi).mpr u.ge)
    have l := level_le F (Y i)
    have w := level_le F (Y j)
    have v : level F (Y i)=level F (Y j) := by
      unfold g at eq;split at eq <;> omega
    have z : level D (Y i)=level D (Y j) :=
      le_antisymm ((used_le hi hj).mp v.le) ((used_le hj hi).mp v.ge)
    simp only [square,a,b,u,z]
  have s : T.image g ⊆ range (#E+#F+1) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (up j))
  simpa only [card_range] using card_le_card s
end CycleLengths.Shorten
