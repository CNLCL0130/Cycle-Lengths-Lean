import CycleLengths.Facing
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}

variable {i j k l : ℕ} {W : Row}

lemma rail_dir (u : Run D P.extent) (v : P.valid) : (P.map (pos D)).valid := by
  obtain ⟨a,b,c,d⟩ := P.full v
  obtain ⟨s,h⟩ := u.sign
  rcases v with ⟨x,y,z⟩|⟨x,y,z⟩
  · have m := h _ a _ b x
    have n := h _ b _ c y
    have o := h _ c _ d z
    cases s
    · exact .inr ⟨o,n,m⟩
    exact .inl ⟨m,n,o⟩
  have m := h _ d _ c x
  have n := h _ c _ b y
  have o := h _ b _ a z
  cases s
  · exact .inl ⟨o,n,m⟩
  exact .inr ⟨m,n,o⟩

structure Pivots (D : List ℕ) (P Q : Rail) (W : Row) (E : LinksSet) (i j k l : ℕ) : Prop where
  mem : i ∈ P.extent ∧ j ∈ P.extent ∧ k ∈ Q.extent ∧ l ∈ Q.extent
  first : Cut W D i j
  other : (Opposed D P Q ∧ Cut W D l k) ∨ Cut W D k l
  one : (chordGraph E).Adj i k
  two : (chordGraph E).Adj j l
  join : ∀ D', Touch D' j l → Bond D' P Q

lemma front (a : Run D P.extent) (b : Run D Q.extent) (o : FirstIn D P.extent Q.extent)
    (p : P.valid) (q : Q.valid) (s : reserves P Q ⊆ W) (t : ties P Q ⊆ E) (d : D.Nodup)
    (u : (P.map (pos D)).ordered) : Pivots D P Q W E P.a P.b Q.a Q.b := by
  obtain ⟨w,x,_,_⟩ := P.full p
  obtain ⟨y,z,_,_⟩ := Q.full q
  have i : P.a ≠ Q.a := fun e => (o _ w _ y).ne (congrArg (pos D) e)
  have j : P.b ≠ Q.b := fun e => (o _ x _ z).ne (congrArg (pos D) e)
  have l : pocket P.a P.b ⊆ W := fun _ h => s (mem_union_left _ (mem_union_left _ h))
  have r : pocket Q.a Q.b ⊆ W := fun _ h => s (mem_union_right _ (mem_union_left _ h))
  refine ⟨⟨w,x,y,z⟩,Cut.pocket a w x u.1 (.inl l) d,?_,
    ⟨i,.inr (t (by simp [ties]))⟩,⟨j,.inr (t (by simp [ties]))⟩,fun _ => Or.inl⟩
  rcases rail_dir b q with k|k
  · exact .inr (Cut.pocket b y z k.1 (.inl r) d)
  exact .inl ⟨.inl ⟨u.2.1,k.2.1⟩,Cut.pocket b z y k.2.2 (.inr r) d⟩

lemma select_pivots (a : Run D P.extent) (b : Run D Q.extent) (o : FirstIn D P.extent Q.extent)
    (p : P.valid) (q : Q.valid) (s : reserves P Q ⊆ W) (t : ties P Q ⊆ E) (d : D.Nodup) :
    ∃ i j k l, Pivots D P Q W E i j k l := by
  rcases rail_dir a p with h|h
  · exact ⟨_,_,_,_,front a b o p q s t d h⟩
  have r : reserves P.rev Q.rev ⊆ W := by simpa [reserves,Rail.rev_cuts] using s
  have m : ties P.rev Q.rev ⊆ E := by
    intro i hi
    apply t
    simp only [ties,Rail.rev,mem_insert,mem_singleton] at hi ⊢
    tauto
  have z := front (P:=P.rev) (Q:=Q.rev) (D:=D)
    (by rwa [Rail.rev_ext]) (by rwa [Rail.rev_ext])
    (by rwa [Rail.rev_ext,Rail.rev_ext]) (Rail.rev_order p) (Rail.rev_order q) r m d h
  refine ⟨_,_,_,_,by simpa only [Rail.rev_ext] using z.mem,z.first,?_,z.one,z.two,?_⟩
  · rcases z.other with ⟨u,v⟩|v
    · exact .inl ⟨Or.symm u,v⟩
    exact .inr v
  exact fun _ l => Or.symm (z.join _ l)

lemma ssubset_new (o : g ∉ H) : H ⊂ insert g H :=
  ⟨subset_insert _ _,fun k => o (k (mem_insert_self _ _))⟩

lemma Rig.must_turn (v : Rig n t T f M G U V p q) (a : Progress n G H p q D)
    (m : MaximalAt n G H p q) (hg : g ∈ G) (o : g ∉ H) (z : Facing p q g D P Q)
    {J : Finset BoxName} (u : g ∈ J) :
    ∃ i j k l, Pivots D P Q (held p q J) (wiring p q G) i j k l ∧ Opposed D P Q ∧
      Cut (held p q J) D l k := by
  obtain ⟨x,y,b⟩ := v.released hg a o z
  obtain ⟨_,_,_,vp,vq⟩ := v.faced hg a z
  obtain ⟨i,j,k,l,c⟩ := select_pivots x y b vp vq (Subset.refl (reserves P Q)) (z.ties_sub hg) a.route.simple
  have push {W W' : Row} {x y : ℕ} (r : Cut W D x y) (s : W ⊆ W') : Cut W' D x y :=
    ⟨r.first,r.last,r.lt,fun _ e => s (r.hidden _ e),r.endpt.imp (fun k => s k) (fun k => s k)⟩
  rcases c.other with ⟨op,e⟩|e
  · have s := z.owns u
    exact ⟨i,j,k,l,⟨c.mem,push c.first s,.inl ⟨op,push e s⟩,c.one,c.two,c.join⟩,op,push e s⟩
  have s := z.owns (mem_insert_self g H)
  obtain ⟨D',r,l',j'⟩ := lead_switch a.route (push c.first s) (push e s)
    (b _ c.mem.2.1 _ c.mem.2.2.1) c.one c.two
  exfalso
  apply v.no_step a m (ssubset_new o) (insert_subset hg a.sub) r l'
  intro h hh ne
  have eq := (mem_insert.mp hh).resolve_right ne
  subst h;exact z.bond (c.join _ j')
end CycleLengths.Arrangement
