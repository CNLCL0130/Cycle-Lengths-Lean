import CycleLengths.RotateIndex
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G n} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

variable {p q : ℕ → ℕ}

variable {A : Finset Tile} {I : Finset Row} {J K : Tile → Row}

lemma moved_nested (z : LeavesZero A I J K) (v : NestedRows A J K Prod.fst) (n : ℕ) :
    NestedRows A (moved n ∘ J) (moved n ∘ K) Prod.fst := by
  have w {i j} (a : i ∈ A) (b : j ∈ A) :
      Wraps (moved n ∘ J) (moved n ∘ K) i j ↔ Wraps J K i j :=
    and_congr (moved_ahead n (z.2 _ a).1 (z.2 _ b).1) (moved_ahead n (z.2 _ b).2 (z.2 _ a).2)
  have e {i j} (a : i ∈ A) (b : j ∈ A) := moved_ahead n (z.2 _ a).2 (z.2 _ b).1
  constructor
  · intro i a j b c
    exact ((e a b).or ((e b a).or ((w a b).or (w b a)))).mpr (v.order _ a _ b c)
  · exact fun _ a _ b h => v.different _ a _ b ((e a b).mp h)
  exact fun _ a _ b _ c d u l r => (w b c).mpr
    (v.grouped _ a _ b _ c d u ((w a b).mp l) ((w a c).mp r))

lemma moved_scheme (o : Closes Q) (s : Y ⊆ range (n+1)) (z : LeavesZero A I J K)
    (v : Scheme Q Y h I A J K Prod.fst) :
    Scheme (turn o) (moved n Y) h (I.image (moved n)) A (moved n ∘ J) (moved n ∘ K) Prod.fst := by
  refine ⟨moved_nested z v.nested n,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,b,l,r,t,x,u,y,w,e⟩ := v.pair i hi
    obtain ⟨p,q⟩ := z.2 _ hi
    simp only [Function.comp_apply]
    refine ⟨moved_piece a p,moved_piece b q,(moved_ahead _ p q).mpr l,
      (Nat.add_le_add card_image_le card_image_le).trans r,?_,_,mem_image_of_mem _ u,
      _,mem_image_of_mem _ w,?_⟩
    · have d : 0 ∉ J i ∪ K i := fun h => (mem_union.mp h).elim p q
      simp only [moved,← image_union]
      exact moved_support o (union_subset a.fit b.fit) s d t
    rw [turn_read _ (Nat.le_of_lt_succ (mem_range.mp (a.fit u))),
      turn_read _ (Nat.le_of_lt_succ (mem_range.mp (b.fit w)))]
    exact e
  · intro x hx
    obtain ⟨b,l,rfl⟩ := mem_image.mp hx
    obtain ⟨p,q,t⟩ := v.single _ l
    exact ⟨moved_piece p (z.1 _ l),card_image_le.trans q,moved_support o p.fit s (z.1 _ l) t⟩
  · intro x hx y hy ne
    obtain ⟨a,l,rfl⟩ := mem_image.mp hx
    obtain ⟨b,r,rfl⟩ := mem_image.mp hy
    exact moved_dis (v.single _ l).1.fit (v.single _ r).1.fit
      (v.unique _ l _ r (fun e => ne (congrArg _ e)))
  · intro i hi x hx
    obtain ⟨a,l,rfl⟩ := mem_image.mp hx
    have p := (v.single _ l).1.fit
    obtain ⟨u,w⟩ := v.separate _ hi _ l
    exact ⟨moved_dis p (v.pair _ hi).1.fit u,moved_dis p (v.pair _ hi).2.1.fit w⟩
  intro x hx
  obtain ⟨i,l,rfl⟩ := mem_image.mp hx
  rcases v.cover i l with ⟨x,u,w⟩|⟨b,u,w⟩
  · exact .inl ⟨_,mem_image_of_mem _ u,mem_image_of_mem _ w⟩
  refine .inr ⟨b,u,?_⟩
  simp only [Function.comp_apply,moved,← image_union]
  exact mem_image_of_mem _ w
end CycleLengths.Cutting
