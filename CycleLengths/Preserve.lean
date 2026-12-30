import CycleLengths.Rig
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}

lemma Rig.contained (v : Rig n t T f M G U V p q) (hg : g ∈ G) :
    (p g).cuts ⊆ U g ∧ (q g).cuts ⊆ V g ∧
    (p g).spine ⊆ U g ∧ (q g).spine ⊆ V g := by
  obtain ⟨l,m,_⟩ := v.sides.pieces g hg
  obtain ⟨a,b⟩ := v.sits g hg
  exact ⟨Rail.cuts_sub a l.solid,Rail.cuts_sub b m.solid,
    Rail.spine_sub a l.solid,Rail.spine_sub b m.solid⟩

lemma Rig.mark (v : Rig n t T f M G U V p q) : Disjoint M (held p q G) := by
  apply disjoint_left.mpr
  intro x m z
  obtain ⟨g,hg,y⟩ := mem_biUnion.mp z
  obtain ⟨a,b,_⟩ := v.contained hg
  obtain ⟨_,_,c,d,_⟩ := v.sides.pieces g hg
  exact (mem_union.mp y).elim (fun e => disjoint_left.mp c (a e) m)
    (fun e => disjoint_left.mp d (b e) m)

lemma Rig.other (v : Rig n t T f M G U V p q) (hg : g ∈ G) (hh : h ∈ G) (ne : g ≠ h) :
    Disjoint (U g ∪ V g) (U h ∪ V h) := by
  obtain ⟨a,b,c,d⟩ := v.sides.separate _ hg _ hh ne
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨a.dis,b.dis⟩,
    disjoint_union_right.mpr ⟨c.dis,d.dis⟩⟩

lemma Rig.out (v : Rig n t T f M G U V p q) (hg : g ∈ G) (s : H ⊆ G)
    (l : X ⊆ U g ∪ V g) (d : g ∈ H → Disjoint X (reserves (p g) (q g))) :
    Disjoint X (held p q H) := by
  apply disjoint_left.mpr
  intro i hi k
  obtain ⟨h,hh,y⟩ := mem_biUnion.mp k
  by_cases e : g=h
  · subst h;exact disjoint_left.mp (d hh) hi y
  obtain ⟨a,b,_⟩ := v.contained (s hh)
  exact disjoint_left.mp (v.other hg (s hh) e) (l hi) (union_subset_union a b y)

lemma Rig.free (v : Rig n t T f M G U V p q) (hg : g ∈ G) :
    Disjoint (p g).spine (held p q G) ∧ Disjoint (q g).spine (held p q G) := by
  obtain ⟨a,b,c,d⟩ := v.contained hg
  obtain ⟨_,_,_,_,l⟩ := v.sides.pieces g hg
  obtain ⟨x,y⟩ := v.valid g hg
  refine ⟨v.out hg (Subset.refl _) (Subset.trans c subset_union_left) (fun _ => ?_),
    v.out hg (Subset.refl _) (Subset.trans d subset_union_right) (fun _ => ?_)⟩
  · exact disjoint_union_right.mpr ⟨Rail.spine_free x,l.dis.mono c b⟩
  exact disjoint_union_right.mpr ⟨l.dis.symm.mono d a,Rail.spine_free y⟩

lemma Rig.spines (v : Rig n t T f M G U V p q) (hg : g ∈ G)
    (i : Intact (n+1) (held p q G) D) :
    Run D (p g).spine ∧ Run D (q g).spine ∧ Disjoint (p g).spine (q g).spine := by
  obtain ⟨_,_,c,d⟩ := v.contained hg
  obtain ⟨a,b,_,_,l⟩ := v.sides.pieces g hg
  obtain ⟨x,y⟩ := v.free hg
  exact ⟨i.run (segment_solid _ _) (Subset.trans c a.fit) x,
    i.run (segment_solid _ _) (Subset.trans d b.fit) y,l.dis.mono c d⟩

lemma Rig.open_sides (v : Rig n t T f M G U V p q) (hg : g ∈ G) (s : H ⊆ G)
    (o : g ∉ H) (i : Intact (n+1) (held p q H) D) :
    Run D (U g) ∧ Run D (V g) ∧ Disjoint (U g) (V g) := by
  obtain ⟨a,b,_,_,l⟩ := v.sides.pieces g hg
  have d := v.out hg s (Subset.refl _) (fun z => (o z).elim)
  exact ⟨i.run a.solid a.fit (d.mono_left subset_union_left),
    i.run b.solid b.fit (d.mono_left subset_union_right),l.dis⟩

lemma Bond.persist {D' : List ℕ} (u : Bond D P Q) (r : Remains X D D')
    (p : Disjoint P.spine X) (q : Disjoint Q.spine X) : Bond D' P Q :=
  u.imp (r.edges _ _ (disjoint_left.mp p P.spine_b) (disjoint_left.mp q Q.spine_b))
    (r.edges _ _ (disjoint_left.mp p P.spine_c) (disjoint_left.mp q Q.spine_c))

structure Progress (n : ℕ) (G H : Finset BoxName) (p q : BoxName → Rail) (D : List ℕ) : Prop where
  sub : H ⊆ G
  route : Reroute (basePath n (wiring p q G)) D
  intact : Intact (n+1) (held p q H) D
  done : ∀ g ∈ H, Bond D (p g) (q g)

lemma Progress.full (a : Progress n G H p q D) : Intact (n+1) (held p q G) D :=
  ⟨fun _ l h => a.intact.mem _ l (fun k => h (held_mono p q a.sub k)),
    fun _ l h j => a.intact.step _ l (fun k => h (held_mono p q a.sub k))
      (fun k => j (held_mono p q a.sub k))⟩

def MaximalAt (n : ℕ) (G H : Finset BoxName) (p q : BoxName → Rail) :=
  ∀ J D, Progress n G J p q D → #J ≤ #H

lemma maximal_progress (n : ℕ) (G : Finset BoxName) (p q : BoxName → Rail) :
    ∃ H D, Progress n G H p q D ∧ MaximalAt n G H p q := by
  classical
  let S := G.powerset.filter fun H => ∃ D, Progress n G H p q D
  have e : ∅ ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),block 0 n,empty_subset _,initial_route n _,
      by simpa [held,initial] using (initial_sound n ∅ id ∅).intact,by simp⟩
  obtain ⟨H,h,m⟩ := exists_max_image S card ⟨_,e⟩
  obtain ⟨D,v⟩ := (mem_filter.mp h).2
  exact ⟨H,D,v,fun J A z => m _ (mem_filter.mpr ⟨mem_powerset.mpr z.sub,A,z⟩)⟩

lemma Rig.no_step {J : Finset BoxName} {D' : List ℕ}
    (v : Rig n t T f M G U V p q) (a : Progress n G H p q D) (m : MaximalAt n G H p q)
    (s : H ⊂ J) (b : J ⊆ G) (r : Reroute (basePath n (wiring p q G)) D')
    (l : Remains (held p q J) D D') (done : ∀ g ∈ J, g ∉ H → Bond D' (p g) (q g)) : False := by
  apply (not_le_of_gt (card_lt_card s)) (m J D' ⟨b,r,l.intact a.intact
    (held_mono p q s.1) a.route.simple r.simple,?_⟩)
  intro i hi
  by_cases e : i ∈ H
  · obtain ⟨x,y⟩ := v.free (b hi)
    exact (a.done _ e).persist l (x.mono_right (held_mono p q b)) (y.mono_right (held_mono p q b))
  exact done _ hi e
end CycleLengths.Arrangement
