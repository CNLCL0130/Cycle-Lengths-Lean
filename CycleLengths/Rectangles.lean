import CycleLengths.Blocks

namespace CycleLengths.Links
open Finset
variable {S T U : Row} {f : ℕ → ℕ} {p : ℕ}

def Thin (S : Row) (f : ℕ → ℕ) (p : ℕ) :=
  ∀ y, #(S.filter (fun x => f x = y)) ≤ p

lemma Thin.sub (h : Thin S f p) (s : T ⊆ S) : Thin T f p :=
  fun y => (card_le_card (filter_subset_filter _ s)).trans (h y)

lemma cut (h : Thin S f p) (pos : S.Nonempty) :
    ∃ a : ℕ, #S ≤ 2*#(S.filter (fun i => f i ≤ a)) ∧
      #S ≤ 2*#(S.filter (fun i => a < f i)) + 2*p := by
  let L := fun a => S.filter fun i => f i ≤ a
  let W := fun a => S.filter fun i => a < f i
  let A := S.image f
  have ne : A.Nonempty := pos.image _
  let H := A.filter fun i => #S ≤ 2 * #(L i)
  have e : L (A.max' ne) = S :=
    filter_eq_self.mpr fun i hi => le_max' _ _ (mem_image_of_mem f hi)
  have nh : H.Nonempty := ⟨_,mem_filter.mpr ⟨max'_mem A ne,by rw [e];omega⟩⟩
  let a := H.min' nh
  have g : a ∈ H := min'_mem _ _
  refine ⟨a,(mem_filter.mp g).2,?_⟩
  let B := S.filter fun i => f i < a
  have low : 2*#B ≤ #S := by
    rcases B.eq_empty_or_nonempty with hb|hb
    · simp [hb]
    obtain ⟨x,hx,mx⟩ := exists_max_image B f hb
    obtain ⟨xs,xa⟩ := mem_filter.mp hx
    have sub : B ⊆ L (f x) := fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,mx _ hj⟩
    have le := card_le_card sub
    by_contra! bad
    exact (not_le_of_gt xa) (show a ≤ f x from min'_le _ _
      (mem_filter.mpr ⟨mem_image_of_mem _ xs,by omega⟩))
  let E := S.filter fun i => f i = a
  have all : S ⊆ B ∪ E ∪ W a := by
    intro i hi
    simp only [B,E,W,mem_union,mem_filter,hi,true_and]
    omega
  have := (card_le_card all).trans (card_union_le _ _)
  have := card_union_le B E
  have : #E ≤ p := h a
  change #S ≤ 2*#(W a)+2*p
  omega

/-- A bisection on both tracks keeps a large diagonal or a large antidiagonal. -/
theorem bisect (h : Thin S f p) (hp : 0 < p) (m : ℕ) (hm : p ≤ m) (size : 16*m ≤ #S) :
    ∃ A B : Row, A ⊆ S ∧ B ⊆ S ∧ m ≤ #A ∧ m ≤ #B ∧
      (Before f A B ∨ ∀ i ∈ A, ∀ j ∈ B, i < j ∧ f j < f i) := by
  have h0 : Thin S id p := by
    intro y
    have sub : S.filter (fun i => id i = y) ⊆ {y} :=
      fun i hi => mem_singleton.mpr (mem_filter.mp hi).2
    exact (card_le_card sub).trans (by simp;omega)
  have pos := card_pos.mp (show 0 < #S by omega)
  obtain ⟨x,l,r⟩ := cut h0 pos
  obtain ⟨y,t,b⟩ := cut h pos
  let A := S.filter fun i => i ≤ x ∧ f i ≤ y
  let B := S.filter fun i => i ≤ x ∧ y < f i
  let C := S.filter fun i => x < i ∧ f i ≤ y
  let D := S.filter fun i => x < i ∧ y < f i
  have s1 : S.filter (fun i => id i ≤ x) ⊆ A ∪ B := by
    intro i hi
    obtain ⟨a,e⟩ := mem_filter.mp hi
    simp [A,B,a,show i ≤ x from e,le_or_gt (f i) y]
  have s2 : S.filter (fun i => x < id i) ⊆ C ∪ D := by
    intro i hi
    obtain ⟨a,e⟩ := mem_filter.mp hi
    simp [C,D,a,show x < i from e,le_or_gt (f i) y]
  have s3 : S.filter (fun i => f i ≤ y) ⊆ A ∪ C := by
    intro i hi
    obtain ⟨a,e⟩ := mem_filter.mp hi
    simp [A,C,a,e,le_or_gt i x]
  have s4 : S.filter (fun i => y < f i) ⊆ B ∪ D := by
    intro i hi
    obtain ⟨a,e⟩ := mem_filter.mp hi
    simp [B,D,a,e,le_or_gt i x]
  have := (card_le_card s1).trans (card_union_le _ _)
  have := (card_le_card s2).trans (card_union_le _ _)
  have := (card_le_card s3).trans (card_union_le _ _)
  have := (card_le_card s4).trans (card_union_le _ _)
  by_cases z : m ≤ #A ∧ m ≤ #D
  · refine ⟨A,D,filter_subset _ _,filter_subset _ _,z.1,z.2,.inl ?_⟩
    intro i hi j hj
    obtain ⟨_,a,b⟩ := mem_filter.mp hi
    obtain ⟨_,c,d⟩ := mem_filter.mp hj
    omega
  refine ⟨B,C,filter_subset _ _,filter_subset _ _,by omega,by omega,.inr ?_⟩
  intro i hi j hj
  obtain ⟨_,a,b⟩ := mem_filter.mp hi
  obtain ⟨_,c,d⟩ := mem_filter.mp hj
  omega

def Chain (R : Row → Row → Prop) (S : Row) (p k : ℕ) :=
  ∃ L : List Row, k ≤ L.length ∧ L.Pairwise R ∧ ∀ A ∈ L, A ⊆ S ∧ p ≤ #A

variable {R : Row → Row → Prop} {k : ℕ}
lemma Chain.mono (h : Chain R T p k) (sub : T ⊆ S) : Chain R S p k := by
  obtain ⟨L,l,r,m⟩ := h
  exact ⟨L,l,r,fun a ha => ⟨(m a ha).1.trans sub,(m a ha).2⟩⟩

lemma Chain.append (h : Chain R T p k) (g : Chain R U p k) (a : T ⊆ S) (b : U ⊆ S)
    (r : ∀ X ⊆ T, ∀ Y ⊆ U, R X Y) (pos : 0 < k) : Chain R S p (k+1) := by
  obtain ⟨L,l,q,m⟩ := h
  obtain ⟨M,v,d,w⟩ := g
  refine ⟨L ++ M,by rw [List.length_append]; omega,List.pairwise_append.mpr
    ⟨q,d,fun X hx Y hy => r X (m X hx).1 Y (w Y hy).1⟩,?_⟩
  intro X hx
  rcases List.mem_append.mp hx with hx|hx
  · exact ⟨(m X hx).1.trans a,(m X hx).2⟩
  exact ⟨(w X hx).1.trans b,(w X hx).2⟩

def Down (f : ℕ → ℕ) (A B : Row) := ∀ i ∈ A, ∀ j ∈ B, i < j ∧ f j < f i

lemma single_chain (R : Row → Row → Prop) (h : p ≤ #S) : Chain R S p 1 :=
  ⟨[S],le_rfl,by simp,by simpa using h⟩

theorem rectangles (h : Thin S f p) (hp : 0 < p) (k l : ℕ)
    (size : 16^(k+l)*p ≤ #S) :
    Chain (Before f) S p (k+1) ∨ Chain (Down f) S p (l+1) := by
  induction k generalizing S l with
  | zero =>
    exact .inl (single_chain _ ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans size))
  | succ k ih =>
    induction l generalizing S with
    | zero =>
      exact .inr (single_chain _ ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans size))
    | succ l jh =>
      let m := 16^(k+(l+1))*p
      have hm : p ≤ m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
      have H : 16*m ≤ #S := by
        rw [Nat.succ_add,pow_succ',Nat.mul_assoc] at size
        exact size
      obtain ⟨A,B,a,b,x,y,r⟩ := bisect h hp m hm H
      rcases r with u|d
      · rcases ih (h.sub a) (l+1) x with g|g
        · rcases ih (h.sub b) (l+1) y with w|w
          · exact .inl (g.append w a b (fun _ s _ t => u.sub s t) (Nat.succ_pos _))
          exact .inr (w.mono b)
        exact .inr (g.mono a)
      have eq : m = 16^(k+1+l)*p := by rw [show k+1+l=k+(l+1) by omega]
      rw [eq] at x y
      rcases jh (h.sub a) x with g|g
      · exact .inl (g.mono a)
      rcases jh (h.sub b) y with w|w
      · exact .inl (w.mono b)
      exact .inr (g.append w a b (fun _ s _ t _ i _ j => d _ (s i) _ (t j)) (Nat.succ_pos _))
end CycleLengths.Links
