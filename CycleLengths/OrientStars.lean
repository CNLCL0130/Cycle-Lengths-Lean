import CycleLengths.ArrowCost
namespace CycleLengths.Stars
open Finset Mesh Shorten
variable {n m i : ℕ} {E : ℕ → ℕ → Prop} {F : Stars n E} {A B : Row}

def zone (F : Stars n E) (A : Row) := (range n).filter (fun i => F.f i ∈ A)
def leaves (F : Stars n E) (A : Row) := F.zone A \ A

lemma zone_count (F : Stars n E) (A : Row) : #(F.zone A) = ∑ c ∈ A, F.size c := by
  symm;exact sum_card_fiberwise_eq_card_filter (range n) A F.f

lemma zone_dis (F : Stars n E) (h : Disjoint A B) : Disjoint (F.zone A) (F.zone B) :=
  disjoint_left.mpr fun _ a b => disjoint_left.mp h (mem_filter.mp a).2 (mem_filter.mp b).2

lemma zone_contains (s : A ⊆ F.centres) : A ⊆ F.zone A := by
  intro c hc
  obtain ⟨a,b⟩ := mem_filter.mp (s hc)
  exact mem_filter.mpr ⟨a,b.symm ▸ hc⟩

lemma leaves_count (s : A ⊆ F.centres) : #(F.leaves A)+#A=∑ c ∈ A, F.size c := by
  rw [← zone_count]
  exact card_sdiff_add_card_eq_card (zone_contains s)

lemma leaves_adj (hi : i ∈ F.leaves A) : i<n ∧ F.f i ∈ A ∧ E i (F.f i) := by
  obtain ⟨u,out⟩ := mem_sdiff.mp hi
  obtain ⟨h,v⟩ := mem_filter.mp u
  have l := mem_range.mp h
  exact ⟨l,v,F.adj _ l (fun e => out (e ▸ v))⟩

structure Orientation (F : Stars n E) (f : ℕ → ℕ) : Prop where
  bd : ∀ x<n, f x<n
  within : ∀ x<n, F.f (f x)=F.f x
  chord : ∀ x<n, E x (f x)
  leaf : ∀ x<n, F.f x ≠ x → f x=F.f x

theorem orient (F : Stars n E) (sym : Symmetric E) : ∃ f, F.Orientation f := by
  have ex (x : ℕ) (hx : x<n) :
      ∃ y<n, F.f y=F.f x ∧ E x y ∧ (F.f x ≠ x → y=F.f x) := by
    by_cases eq : F.f x=x
    · obtain ⟨y,hy,ne,ey⟩ := F.leaf x hx eq
      exact ⟨y,hy,ey.trans eq.symm,sym (ey ▸ F.adj y hy (fun v => ne (v.symm.trans ey))),
        fun g => False.elim (g eq)⟩
    exact ⟨_,F.bound x hx,F.idem x hx,F.adj _ hx eq,fun _ => rfl⟩
  choose! f a b c d using ex
  exact ⟨f,a,b,c,d⟩

variable {f : ℕ → ℕ}

lemma Orientation.stay (u : F.Orientation f) (h : i ∈ F.zone A) : f i ∈ F.zone A := by
  obtain ⟨e,w⟩ := mem_filter.mp h
  have l := mem_range.mp e
  exact mem_filter.mpr ⟨mem_range.mpr (u.bd i l),(u.within i l).symm ▸ w⟩

lemma Orientation.heads (u : F.Orientation f) (cap : ∀ x ∈ A, F.size x ≤ m) (y : ℕ) :
    #(Shorten.heads (F.zone A) f {y}) ≤ m := by
  by_cases v : F.f y ∈ A
  · apply le_trans _ (cap _ v)
    apply card_le_card
    intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    have l := (mem_filter.mp h).1
    rw [mem_singleton] at e
    exact mem_filter.mpr ⟨l,(u.within x (mem_range.mp l)).symm.trans (congrArg F.f e)⟩
  suffices Shorten.heads (F.zone A) f {y} = ∅ by simp [this]
  apply eq_empty_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨h,e⟩ := mem_filter.mp hx
  exact v ((mem_singleton.mp e) ▸ (mem_filter.mp (u.stay h)).2)

lemma Orientation.covers (u : F.Orientation f) (hi : i ∈ F.leaves A) :
    Shorten.edge i (F.f i) ∈ (F.zone A).image (Shorten.arrow f) := by
  obtain ⟨h,g,_⟩ := leaves_adj hi
  have ne : F.f i ≠ i := fun e => (mem_sdiff.mp hi).2 (e ▸ g)
  exact mem_image.mpr ⟨i,(mem_sdiff.mp hi).1,by rw [arrow,u.leaf i h ne]⟩
end CycleLengths.Stars
