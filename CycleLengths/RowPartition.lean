import CycleLengths.RowPieces
namespace CycleLengths.Arrangement
open Finset SimpleGraph Mesh Segment
variable {ι κ V : Type*} [DecidableEq ι] [DecidableEq κ] {G : SimpleGraph V} {n h : ℕ}
  {P : Segment G n} {K : Row} {I : Finset Row} {F : Finset ι} {L R : ι → Row} {tag : ι → κ}
  {Q : ι → Duo n} {A : Row → Slice n}

omit [DecidableEq ι] [DecidableEq κ] in
lemma Scheme.total (v : Scheme P K h I F L R tag) (a : ∀ x ∈ I, (A x).row=x)
    (l : ∀ i ∈ F, (Q i).L.row=L i) (r : ∀ i ∈ F, (Q i).R.row=R i) :
    #K ≤ (∑ x ∈ I.image A, Slice.count K x) + ∑ i ∈ F, (Q i).count K := by
  let U := (I.image A).biUnion (fun x => x.row ∩ K)
  let W := F.biUnion (fun i => ((Q i).L.row ∩ K) ∪ ((Q i).R.row ∩ K))
  have sub : K ⊆ U ∪ W := by
    intro x hx
    rcases v.cover _ hx with ⟨b,hb,m⟩|⟨i,hi,t⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_image_of_mem _ hb,mem_inter.mpr
        ⟨by rwa [a _ hb],hx⟩⟩)
    refine mem_union_right _ (mem_biUnion.mpr ⟨_,hi,?_⟩)
    rw [l _ hi,r _ hi,← union_inter_distrib_right]
    exact mem_inter.mpr ⟨t,hx⟩
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le ?_))
  exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_union_le _ _)

omit [DecidableEq ι] [DecidableEq κ] in
lemma Scheme.singles (v : Scheme P K h I F L R tag) (a : ∀ x ∈ I, (A x).row=x) :
    P.Singles (I.image A) K h := by
  constructor
  · intro x hx y hy ne
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    apply separate_row
    rw [a _ hb,a _ hc]
    exact v.unique _ hb _ hc (fun e => ne (congrArg A e))
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    rw [← Slice.card,a _ hb]
    exact (v.single _ hb).2.1
  intro x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  apply Supports.single
  rw [a _ hb]
  exact (v.single _ hb).2.2

omit [DecidableEq ι] [DecidableEq κ] in
lemma Scheme.panel (v : Scheme P K h I F L R tag) (a : ∀ x ∈ I, (A x).row=x)
    (l : ∀ i ∈ F, (Q i).L.row=L i) (r : ∀ i ∈ F, (Q i).R.row=R i) :
    Panel P K h F Q tag ⟨0,n,Nat.zero_le _,le_rfl⟩ (I.image A) := by
  refine ⟨v.nested.laminar l r,?_,fun _ _ => ⟨Nat.zero_le _,Slice.bound _⟩,
    ⟨Nat.zero_le _,fun _ _ => ⟨Nat.zero_le _,Slice.bound _⟩⟩,?_⟩
  · intro i hi
    obtain ⟨_,_,_,b,s,w⟩ := v.pair _ hi
    apply Supports.live
    · rw [l _ hi,r _ hi];exact s
    · rw [← Slice.card,← Slice.card,l _ hi,r _ hi];exact b
    rw [l _ hi,r _ hi];exact w
  intro i hi x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  have y := v.separate _ hi _ hb
  apply row_away
  · rw [l _ hi,a _ hb];exact y.1
  rw [r _ hi,a _ hb];exact y.2

theorem Scheme.partition (v : Scheme P K h I F L R tag) (hn : 0<n) :
    P.Partition K h #I #F #(F.image tag) := by
  classical
  have fit : K ⊆ range (n+1) := by
    intro x hx
    rcases v.cover _ hx with ⟨b,hb,m⟩|⟨i,hi,t⟩
    · exact (v.single _ hb).1.fit m
    exact (union_subset (v.pair _ hi).1.fit (v.pair _ hi).2.1.fit) t
  letI : Nonempty (Slice n) := ⟨⟨0,n,Nat.zero_le _,le_rfl⟩⟩
  letI : Nonempty (Duo n) := ⟨⟨⟨0,0,le_rfl,Nat.zero_le _⟩,⟨n,n,le_rfl,le_rfl⟩,hn⟩⟩
  choose! A a using fun x hx => (v.single x hx).1.slice
  choose! Q l r using fun i hi => (v.pair i hi).1.duo (v.pair i hi).2.1 (v.pair i hi).2.2.1
  have inj : Set.InjOn A ↑I := by
    intro x hx y hy e
    exact (a _ hx).symm.trans ((congrArg Slice.row e).trans (a _ hy))
  have p := (v.panel a l r).partition (v.singles a) fit (v.total a l r)
  rwa [card_image_of_injOn inj] at p
end CycleLengths.Arrangement
