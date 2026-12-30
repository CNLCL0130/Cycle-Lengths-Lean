import CycleLengths.Pivots
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}

variable {S B : Rail} {i : ℕ}

lemma Rail.diff (v : P.valid) : P.b ≠ P.c := by
  rcases v with h|h
  · exact h.2.1.ne
  exact h.2.1.ne.symm

lemma valid_ne (a : Run D P.spine) (v : P.valid) : pos D P.b ≠ pos D P.c :=
  fun e => Rail.diff v ((List.idxOf_inj (a.mem _ P.spine_b) (a.mem _ P.spine_c)).mp e)

lemma Bond.opposite (e : Bond D P Q) (a : Run D P.spine) (b : Run D Q.spine)
    (l : FirstIn D P.spine Q.spine) (u : P.valid) (v : Q.valid) (m : D.Nodup) :
    Opposed D P Q := by
  have x := valid_ne a u
  have y := valid_ne b v
  have i := l _ P.spine_c _ Q.spine_b
  have j := l _ P.spine_b _ Q.spine_c
  unfold Opposed
  rcases e with d|d
  · have k := d.distance m (a.mem _ P.spine_b) (b.mem _ Q.spine_b)
    unfold apart at k;omega
  have k := d.distance m (a.mem _ P.spine_c) (b.mem _ Q.spine_c)
  unfold apart at k;omega

lemma Bond.closed (e : Bond D P Q) (a : Run D P.spine) (b : Run D Q.spine) (m : D.Nodup)
    (y : i ∈ D) (l : pos D P.b<pos D i) (r : pos D i<pos D Q.b) :
    i ∈ P.spine ∨ i ∈ Q.spine := by
  rcases e with d|d
  · have k := d.distance m (a.mem _ P.spine_b) (b.mem _ Q.spine_b)
    unfold apart at k;omega
  have k := d.distance m (a.mem _ P.spine_c) (b.mem _ Q.spine_c)
  unfold apart at k
  rw [← read_pos y]
  rcases le_total (pos D i) (pos D P.c) with j|j
  · exact .inl (a.between P.spine_b P.spine_c l.le j).1
  rcases j.eq_or_lt with f|f
  · exact .inl (a.between P.spine_b P.spine_c l.le f.ge).1
  exact .inr (b.between Q.spine_c Q.spine_b (by omega) r.le).1

lemma Facing.back {D' : List ℕ} (l : Facing p q g D P Q) (b : Bond D' (p g) (q g)) :
    Bond D' P Q := by
  rcases l.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact b
  exact b.symm

lemma Rig.opposite (v : Rig n t T f M G U V p q) (a : Progress n G H p q D)
    (m : MaximalAt n G H p q) (hg : g ∈ G) (z : Facing p q g D P Q) : Opposed D P Q := by
  by_cases o : g ∈ H
  · obtain ⟨x,y,b,u,l⟩ := v.faced hg a z
    exact (z.back (a.done _ o)).opposite x y b u l a.route.simple
  obtain ⟨_,_,_,_,_,w,_⟩ := v.must_turn a m hg o z hg
  exact w

lemma Rig.axes (v : Rig n t T f M G U V p q) (hg : g ∈ G) (z : Facing p q g D P Q) :
    P.spine ⊆ U g ∪ V g ∧ Q.spine ⊆ U g ∪ V g := by
  obtain ⟨_,_,x,y⟩ := v.contained hg
  have u : (p g).spine ⊆ U g ∪ V g := Subset.trans x subset_union_left
  have w : (q g).spine ⊆ U g ∪ V g := Subset.trans y subset_union_right
  rcases z.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨u,w⟩
  exact ⟨w,u⟩

lemma Rig.unbonded (v : Rig n t T f M G U V p q) (a : Progress n G H p q D)
    (hg : g ∈ G) (z : Facing p q g D P Q) (mi : i ∈ D) (out : i ∉ U g ∪ V g)
    (l : pos D P.b<pos D i) (r : pos D i<pos D Q.b) : g ∉ H := by
  intro o
  obtain ⟨x,y,_⟩ := v.faced hg a z
  obtain ⟨u,w⟩ := v.axes hg z
  exact out (((z.back (a.done _ o)).closed x y a.route.simple mi l r).elim (fun e => u e) (fun e => w e))

theorem Rig.no_alternate (v : Rig n t T f M G U V p q) (a : Progress n G H p q D)
    (m : MaximalAt n G H p q) (hg : g ∈ G) (hh : h ∈ G) (ne : g ≠ h)
    (z : Facing p q g D P Q) (y : Facing p q h D S B)
    (l : pos D P.b<pos D S.b) (r : pos D S.b<pos D Q.b) (k : pos D Q.b<pos D B.b) : False := by
  have d := v.other hg hh ne
  obtain ⟨_,q',_,u,w⟩ := v.faced hg a z
  obtain ⟨s',_,_,f,j⟩ := v.faced hh a y
  have o := v.unbonded a hg z (s'.mem _ S.spine_b)
    (disjoint_left.mp d.symm ((v.axes hh y).1 S.spine_b)) l r
  have o' := v.unbonded a hh y (q'.mem _ Q.spine_b)
    (disjoint_left.mp d ((v.axes hg z).2 Q.spine_b)) r k
  obtain ⟨t₁,t₂,_⟩ := v.released hg a o z
  obtain ⟨t₃,t₄,_⟩ := v.released hh a o' y
  obtain ⟨p₁,p₂⟩ := v.reach hg z
  obtain ⟨p₃,p₄⟩ := v.reach hh y
  have e := t₁.order t₃ (d.mono p₁ p₃) (P.full u).2.1 (S.full f).2.1 l
  have e' := t₃.order t₂ (d.symm.mono p₃ p₂) (S.full f).2.1 (Q.full w).2.1 r
  have e'' := t₂.order t₄ (d.mono p₂ p₄) (Q.full w).2.1 (B.full j).2.1 k
  let J := insert g (insert h H)
  have gj : g ∈ J := mem_insert_self _ _
  have hj : h ∈ J := mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨_,_,_,_,c,_,x⟩ := v.must_turn a m hg o z gj
  obtain ⟨_,_,_,_,b,_,x'⟩ := v.must_turn a m hh o' y hj
  obtain ⟨D',r',l',t,t'⟩ := weave a.route c.first b.first x x'
    (e _ c.mem.2.1 _ b.mem.1) (e' _ b.mem.2.1 _ c.mem.2.2.2) (e'' _ c.mem.2.2.1 _ b.mem.2.2.2)
    c.one c.two b.one b.two
  have strict : H ⊂ J := ⟨Subset.trans (subset_insert _ _) (subset_insert _ _),fun s => o (s gj)⟩
  apply v.no_step a m strict (insert_subset hg (insert_subset hh a.sub)) r' l'
  intro i hi hi'
  rcases mem_insert.mp hi with rfl|s
  · exact z.bond (c.join _ t)
  have eq := (mem_insert.mp s).resolve_right hi'
  subst i;exact y.bond (b.join _ t')
end CycleLengths.Arrangement
