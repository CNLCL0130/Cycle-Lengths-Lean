import CycleLengths.Accumulate
namespace CycleLengths.Links
open Finset
def Weak (f : ℕ → ℕ) (S T : Row) :=
  ∀ i ∈ S, ∀ j ∈ T, i < j ∧ f i ≤ f j

def Inversion (f : ℕ → ℕ) (B : Row) :=
  ∃ a ∈ B, ∃ b ∈ B, f b < f a ∧ ∀ x ∈ B, a ≤ x ∧ x ≤ b

variable {S T A B D : Row} {f : ℕ → ℕ}

lemma Inversion.pos (h : Inversion f B) : B.Nonempty := by
  obtain ⟨a,ha,_⟩ := h
  exact ⟨a,ha⟩

lemma Weak.sub (h : Weak f S T) (a : A ⊆ S) (b : B ⊆ T) : Weak f A B :=
  fun _ hi _ hj => h _ (a hi) _ (b hj)

lemma Weak.trans (a : Weak f A B) (b : Weak f B D) (h : B.Nonempty) : Weak f A D := by
  obtain ⟨i,hi⟩ := h
  intro x hx y hy
  exact ⟨(a x hx i hi).1.trans (b i hi y hy).1,(a x hx i hi).2.trans (b i hi y hy).2⟩

theorem max_inversion (f : ℕ → ℕ) (h : ∃ i ∈ S, ∃ j ∈ S, i ≤ j ∧ f j < f i) :
    ∃ A B D : Row, A ⊂ S ∧ B ⊆ S ∧ D ⊂ S ∧ Inversion f B ∧ Weak f A B ∧ Weak f B D ∧
      #S ≤ #A + 3*#B + #D := by
  classical
  obtain ⟨i,hi,j,hj,e,g⟩ := h
  let F := (S ×ˢ S).filter fun p => p.1 ≤ p.2 ∧ f p.2 < f p.1
  have ne : F.Nonempty := ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,e,g⟩⟩
  obtain ⟨⟨a,b⟩,hp,maximal⟩ := exists_max_image F (fun p => #(between S p.1 p.2)) ne
  simp only [F,mem_filter,mem_product] at hp
  obtain ⟨⟨ha,hb⟩,ab,ba⟩ := hp
  let B := between S a b
  have bs : B ⊆ S := filter_subset _ _
  have am : a ∈ B := mem_filter.mpr ⟨ha,le_rfl,ab⟩
  have bm : b ∈ B := mem_filter.mpr ⟨hb,ab,le_rfl⟩
  obtain ⟨l,hl,lo⟩ := exists_min_image B f ⟨a,am⟩
  obtain ⟨r,hr,up⟩ := exists_max_image B f ⟨a,am⟩
  let A := S.filter fun j => j<a ∧ f j ≤ f l
  let D := S.filter fun j => b<j ∧ f r ≤ f j
  let U := S.filter fun j => j<a ∧ f l < f j
  let W := S.filter fun j => b<j ∧ f j < f r
  have u : #U ≤ #B := by
    rcases U.eq_empty_or_nonempty with eq|pos
    · simp [eq]
    obtain ⟨x,hx,mn⟩ := exists_min_image U id pos
    obtain ⟨xs,xa,z⟩ := mem_filter.mp hx
    have al := (mem_filter.mp hl).2.1
    have sub : U ⊆ between S x l := by
      intro y hy
      have g : x ≤ y := mn _ hy
      obtain ⟨ys,ya,_⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨ys,g,ya.le.trans al⟩
    exact (card_le_card sub).trans (maximal (x,l)
      (mem_filter.mpr ⟨mem_product.mpr ⟨xs,bs hl⟩,xa.le.trans al,z⟩))
  have w : #W ≤ #B := by
    rcases W.eq_empty_or_nonempty with eq|pos
    · simp [eq]
    obtain ⟨x,hx,mx⟩ := exists_max_image W id pos
    obtain ⟨xs,xb,z⟩ := mem_filter.mp hx
    have rb := (mem_filter.mp hr).2.2
    have sub : W ⊆ between S r x := by
      intro y hy
      have g : y ≤ x := mx _ hy
      obtain ⟨ys,by',_⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨ys,rb.trans by'.le,g⟩
    exact (card_le_card sub).trans (maximal (r,x)
      (mem_filter.mpr ⟨mem_product.mpr ⟨bs hr,xs⟩,rb.trans xb.le,z⟩))
  refine ⟨A,B,D,(ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨a,ha,by simp [A]⟩,
    bs,(ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨b,hb,by simp [D]⟩,
    ⟨a,am,b,bm,ba,fun _ h => (mem_filter.mp h).2⟩,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨_,g,e⟩ := mem_filter.mp hx
    exact ⟨g.trans_le (mem_filter.mp hy).2.1,e.trans (lo y hy)⟩
  · intro x hx y hy
    obtain ⟨_,g,e⟩ := mem_filter.mp hy
    exact ⟨lt_of_le_of_lt (mem_filter.mp hx).2.2 g,(up x hx).trans e⟩
  have sub : S ⊆ A ∪ U ∪ B ∪ W ∪ D := by
    intro x hx
    simp only [A,U,B,between,W,D,mem_union,mem_filter,hx,true_and]
    omega
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (A ∪ U ∪ B) W
  have := card_union_le (A ∪ U) B
  have := card_union_le A U
  omega

theorem inversions (f : ℕ → ℕ) (S : Row) :
    ∃ L : List Row, L.Pairwise (Weak f) ∧ (∀ B ∈ L, B ⊆ S ∧ Inversion f B) ∧ #S ≤ #(sums S f) + 3 * mass L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ i ∈ S, ∃ j ∈ S, i ≤ j ∧ f j < f i
    case neg =>
      have inj : #(sums S f) = #S := by
        apply card_image_of_injOn
        intro x hx y hy eq
        dsimp at eq
        push_neg at h
        have := h x hx y hy
        have := h y hy x hx
        omega
      exact ⟨[],by simp [inj,mass]⟩
    obtain ⟨A,B,D,ha,hb,hd,bl,l,r,m⟩ := max_inversion f h
    obtain ⟨U,p,u,c⟩ := ih A ha
    obtain ⟨W,q,w,d⟩ := ih D hd
    refine ⟨U ++ B :: W,List.pairwise_append.mpr ⟨p,List.pairwise_cons.mpr
      ⟨fun Y hy => r.sub (Subset.refl _) (w Y hy).1,q⟩,?_⟩,?_,?_⟩
    · intro X hx Y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact l.sub (u X hx).1 (Subset.refl _)
      exact (l.trans r bl.pos).sub (u X hx).1 (w Y hy).1
    · intro X hx
      rcases List.mem_append.mp hx with hx|hx
      · exact ⟨(u X hx).1.trans ha.1,(u X hx).2⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨hb,bl⟩
      exact ⟨(w X hx).1.trans hd.1,(w X hx).2⟩
    have dis : Disjoint (sums A f) (sums D f) := by
      apply disjoint_left.mpr
      intro z hz ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨y,hy,e⟩ := mem_image.mp ht
      obtain ⟨v,k⟩ := l.trans r bl.pos x hx y hy
      omega
    have sumsub : sums A f ∪ sums D f ⊆ sums S f :=
      union_subset (image_subset_image ha.1) (image_subset_image hd.1)
    have card := card_le_card sumsub
    rw [card_union_of_disjoint dis] at card
    simp only [mass,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
    omega
end CycleLengths.Links
