import CycleLengths.Preserve
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}

def Facing (p q : BoxName → Rail) (g : BoxName) (D : List ℕ) (P Q : Rail) :=
  ((P=p g ∧ Q=q g) ∨ (P=q g ∧ Q=p g)) ∧ pos D P.b<pos D Q.b

def Opposed (D : List ℕ) (P Q : Rail) :=
  (pos D P.b<pos D P.c ∧ pos D Q.c<pos D Q.b) ∨
  (pos D P.c<pos D P.b ∧ pos D Q.b<pos D Q.c)

lemma Bond.symm (b : Bond D P Q) : Bond D Q P := b.imp Touch.symm Touch.symm

lemma Facing.bond {D' : List ℕ} (l : Facing p q g D P Q) (b : Bond D' P Q) :
    Bond D' (p g) (q g) := by
  rcases l.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact b
  exact b.symm

lemma ties_symm (P Q : Rail) : ties Q P=ties P Q := by
  unfold ties
  rw [edge_symm Q.a,edge_symm Q.b,edge_symm Q.c,edge_symm Q.d]

lemma Facing.ties_sub (l : Facing p q g D P Q) (hg : g ∈ G) : ties P Q ⊆ wiring p q G := by
  have z : ties (p g) (q g) ⊆ wiring p q G := fun _ e => mem_biUnion.mpr ⟨_,hg,e⟩
  rcases l.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact z
  rwa [ties_symm]

lemma Facing.owns (l : Facing p q g D P Q) (hg : g ∈ H) : reserves P Q ⊆ held p q H := by
  rcases l.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact in_held p q hg
  unfold reserves
  rw [union_comm]
  exact in_held p q hg

lemma left_of {x y : ℕ} (a : Run D X) (b : Run D Y) (d : Disjoint X Y)
    (ix : x ∈ X) (iy : y ∈ Y) : pos D x<pos D y ∨ pos D y<pos D x :=
  lt_or_gt_of_ne (fun e => disjoint_left.mp d ix
    (((List.idxOf_inj (a.mem _ ix) (b.mem _ iy)).mp e).symm ▸ iy))

lemma Rig.face (v : Rig n t T f M G U V p q) (hg : g ∈ G) (a : Progress n G H p q D) :
    ∃ P Q, Facing p q g D P Q := by
  obtain ⟨x,y,l⟩ := v.spines hg a.full
  rcases left_of x y l (p g).spine_b (q g).spine_b with b|b
  · exact ⟨_,_,.inl ⟨rfl,rfl⟩,b⟩
  exact ⟨_,_,.inr ⟨rfl,rfl⟩,b⟩

lemma Rig.faced (v : Rig n t T f M G U V p q) (hg : g ∈ G) (a : Progress n G H p q D)
    (l : Facing p q g D P Q) :
    Run D P.spine ∧ Run D Q.spine ∧ FirstIn D P.spine Q.spine ∧ P.valid ∧ Q.valid := by
  obtain ⟨x,y,d⟩ := v.spines hg a.full
  obtain ⟨u,k⟩ := v.valid _ hg
  rcases l.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨x,y,x.order y d (p g).spine_b (q g).spine_b l.2,u,k⟩
  exact ⟨y,x,y.order x d.symm (q g).spine_b (p g).spine_b l.2,k,u⟩

lemma Rig.reach (v : Rig n t T f M G U V p q) (hg : g ∈ G)
    (l : Facing p q g D P Q) :
    P.extent ⊆ U g ∪ V g ∧ Q.extent ⊆ U g ∪ V g := by
  obtain ⟨x,y,_⟩ := v.sides.pieces _ hg
  obtain ⟨u,k⟩ := v.sits _ hg
  have i : (p g).extent ⊆ U g ∪ V g := Subset.trans (Rail.ext_sub u x.solid) subset_union_left
  have j : (q g).extent ⊆ U g ∪ V g := Subset.trans (Rail.ext_sub k y.solid) subset_union_right
  rcases l.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨i,j⟩
  exact ⟨j,i⟩

lemma sub_run (s : Run D X) (k : Y ⊆ X) (t : Solid Y) : Run D Y :=
  ⟨t,fun _ h => s.mem _ (k h),fun _ h _ m => s.iso _ (k h) _ (k m)⟩

lemma Rig.released (v : Rig n t T f M G U V p q) (hg : g ∈ G) (a : Progress n G H p q D)
    (o : g ∉ H) (l : Facing p q g D P Q) :
    Run D P.extent ∧ Run D Q.extent ∧ FirstIn D P.extent Q.extent := by
  obtain ⟨x,y,d⟩ := v.open_sides hg a.sub o a.intact
  obtain ⟨u,k⟩ := v.sits _ hg
  have i := Rail.ext_sub u x.solid
  have j := Rail.ext_sub k y.solid
  have z : Run D (p g).extent := sub_run x i (segment_solid _ _)
  have w : Run D (q g).extent := sub_run y j (segment_solid _ _)
  have e := ((p g).full (v.valid _ hg).1).2.1
  have b := ((q g).full (v.valid _ hg).2).2.1
  rcases l.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨z,w,z.order w (d.mono i j) e b l.2⟩
  exact ⟨w,z,w.order z (d.symm.mono j i) b e l.2⟩
end CycleLengths.Arrangement
