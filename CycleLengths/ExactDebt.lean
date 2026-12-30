import CycleLengths.BoardSums
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M : Row} {f σ : ℕ → ℕ} {n r i j x y z a b c d : ℕ}
    {ε η u v : ℚ}

lemma excl_tail (T f X i) : location T f i ∈ excluded T f X ↔ i ∈ X := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨j,m,e⟩ := mem_image.mp h
      rwa [← (loc_mono T f).injective e]
    obtain ⟨j,m,e⟩ := mem_image.mp h
    exact (head_diff (mem_filter.mp m).1 _ e.symm).elim
  exact fun h => mem_union_left _ (mem_image_of_mem _ h)

lemma excl_head (m : i ∈ T) (f X) : onHead T f i ∈ excluded T f X ↔ f i ∈ X := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨j,_,e⟩ := mem_image.mp h
      exact (head_diff m _ e).elim
    obtain ⟨j,p,e⟩ := mem_image.mp h
    obtain ⟨k,l⟩ := mem_filter.mp p
    rwa [← head_inj T f k m e]
  exact fun h => mem_union_right _ (mem_image_of_mem _ (show i ∈ heads T f X from mem_filter.mpr ⟨m,h⟩))

lemma excl_union (T f X Y) : excluded T f (X ∪ Y)=excluded T f X ∪ excluded T f Y := by
  have e : heads T f (X ∪ Y)=heads T f X ∪ heads T f Y := by
    ext; simp only [heads,mem_union,mem_filter,and_or_left]
  simp only [excluded,e,image_union,union_assoc,union_left_comm,union_comm]

lemma excl_vertices (T f X) : excluded T f X \ tokens T f = X.image (location T f) := by
  ext i
  rw [mem_sdiff]
  constructor
  · rintro ⟨m,h⟩
    rcases mem_union.mp m with v|v
    · exact v
    obtain ⟨x,hx,rfl⟩ := mem_image.mp v
    exact (h (mem_image_of_mem _ (mem_filter.mp hx).1)).elim
  intro k
  refine ⟨mem_union_left _ k,?_⟩
  intro h
  obtain ⟨x,_,rfl⟩ := mem_image.mp k
  obtain ⟨y,hy,e⟩ := mem_image.mp h
  exact head_diff hy _ e.symm

lemma excl_tokens (T f X) : excluded T f X ∩ tokens T f = (heads T f X).image (onHead T f) := by
  ext i
  constructor
  · intro h
    obtain ⟨m,k⟩ := mem_inter.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp k
    exact mem_image_of_mem _ (show x ∈ heads T f X from
      mem_filter.mpr ⟨hx,(excl_head hx f X).mp m⟩)
  intro h
  refine mem_inter.mpr ⟨mem_union_right _ h,?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact mem_image_of_mem _ (mem_filter.mp hx).1

lemma excl_size (T f X) : #(excluded T f X)=width T f X := by
  rw [← card_sdiff_add_card_inter (excluded T f X) (tokens T f),excl_vertices,excl_tokens,
    card_image_of_injective _ (loc_mono T f).injective,
    card_image_of_injOn (show Set.InjOn (onHead T f) ↑(heads T f X) from
      fun _ h _ k => head_inj T f (mem_filter.mp h).1 (mem_filter.mp k).1)]
  rfl

lemma Corresponds.incoming (s : Corresponds n T f σ) (X : Row) :
    inbound (tokens T f) σ (excluded T f X)=(enters T f X).image (onHead T f) := by
  ext i
  rw [inbound,mem_filter,excl_tokens]
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    obtain ⟨u,v⟩ := mem_filter.mp hx
    rw [s.back _ u,excl_tail] at h
    exact mem_image_of_mem _ (show x ∈ enters T f X from mem_filter.mpr ⟨mem_sdiff.mpr ⟨u,h⟩,v⟩)
  intro m
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  obtain ⟨k,u⟩ := mem_filter.mp hx
  obtain ⟨a,b⟩ := mem_sdiff.mp k
  rw [s.back _ a,excl_tail]
  exact ⟨mem_image_of_mem _ (show x ∈ heads T f X from mem_filter.mpr ⟨a,u⟩),b⟩

theorem Corresponds.exact (s : Corresponds n T f σ) (X ε) :
    debt (tokens T f) σ ε (excluded T f X)=delta T f ε X := by
  have u : Set.InjOn (onHead T f) ↑(enters T f X) := by
    have sub : enters T f X ⊆ T := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
    exact fun _ m _ k => head_inj T f (sub m) (sub k)
  rw [debt,s.incoming,card_image_of_injOn u,excl_vertices,
    card_image_of_injective _ (loc_mono T f).injective,delta_enter]

lemma Arrows.stretched (s : Arrows n T f) (m : b ≤ n) (a : ℕ) :
    excluded T f (Ico a b)=stretch T f a b := by
  ext i
  have line (l : i<n+#T) :
      i ∈ excluded T f (Ico a b) ↔ i ∈ stretch T f a b := by
    have h : i ∈ vertices n T f ∪ tokens T f := by rw [s.line];exact mem_range.mpr l
    rcases mem_union.mp h with u|u
    · obtain ⟨_,_,rfl⟩ := mem_image.mp u
      rw [excl_tail,stretch,mem_Ico,mem_Ico,(loc_mono _ _).le_iff_le,(loc_mono _ _).lt_iff_lt]
    obtain ⟨_,p,rfl⟩ := mem_image.mp u
    rw [excl_head p,stretch,token_inside p]
  constructor
  · intro h
    apply (line ?_).mp h
    apply mem_range.mp
    rw [← s.line]
    rcases mem_union.mp h with u|u
    · obtain ⟨_,p,rfl⟩ := mem_image.mp u
      exact mem_union_left _ (mem_image_of_mem _ (mem_range.mpr ((mem_Ico.mp p).2.trans_le m)))
    obtain ⟨_,p,rfl⟩ := mem_image.mp u
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mp p).1)
  intro h
  have k := (mem_Ico.mp h).2.trans_le ((loc_mono _ _).monotone m)
  rw [s.end_pos] at k
  exact (line k).mpr h
end CycleLengths.Shorten
