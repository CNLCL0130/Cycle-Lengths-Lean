import CycleLengths.Envelopes
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}

variable {s b : BoxName → Rail}

def sidesAt (D : List ℕ) (p : BoxName → Rail) (g : BoxName) := placed D (p g).spine

lemma Rig.layers (v : Rig n t T f M G U V p q) (a : Progress n G H p q D)
    (m : MaximalAt n G H p q) (o : ∀ g ∈ G, Facing p q g D (s g) (b g)) :
    Layers G (sidesAt D s) (sidesAt D b) := by
  have before (g) (hg : g ∈ G) (h) (hh : h ∈ G) (ne : g ≠ h)
      (l : pos D (s g).b < pos D (s h).b) :
      Ahead (sidesAt D b g) (sidesAt D s h) ∨ Wraps (sidesAt D s) (sidesAt D b) g h := by
    have f := o _ hg
    have k := o _ hh
    obtain ⟨x,y,_⟩ := v.faced hg a f
    obtain ⟨u,w,_⟩ := v.faced hh a k
    obtain ⟨c,d⟩ := v.axes hg f
    obtain ⟨i,j⟩ := v.axes hh k
    have z := v.other hg hh ne
    rcases left_of y u (z.mono d i) (b g).spine_b (s h).spine_b with e|e
    · exact .inl (placed_order (z.mono d i) y u e)
    rcases left_of y w (z.mono d j) (b g).spine_b (b h).spine_b with r|r
    · exact (v.no_alternate a m hg hh ne f k l e r).elim
    exact .inr ⟨placed_order (z.mono c i) x u l,placed_order (z.symm.mono j d) w y r⟩
  intro g hg h hh ne
  have f := o _ hg
  have k := o _ hh
  have x := (v.faced hg a f).1
  have y := (v.faced hh a k).1
  have d := (v.other hg hh ne).mono (v.axes hg f).1 (v.axes hh k).1
  rcases left_of x y d (s g).spine_b (s h).spine_b with l|l
  · rcases before _ hg _ hh ne l with z|z
    · exact .inl z
    exact .inr (.inr (.inl z))
  rcases before _ hh _ hg ne.symm l with z|z
  · exact .inr (.inl z)
  exact .inr (.inr (.inr z))

lemma place_dir {o j : Bool} (r : Run D P.spine) (d : earlier o P.b P.c)
    (e : earlier j (pos D P.b) (pos D P.c)) (l : X ⊆ P.spine)
    (u : Y ⊆ P.spine) (h : sideOrder o X Y) :
    sideOrder j (placed D X) (placed D Y) := by
  obtain ⟨s,k⟩ := r.sign
  have v := k.transfer P.spine_b P.spine_c d
  have w : change s o=j := by
    cases a : change s o <;> cases j <;> simp [earlier,a] at v e ⊢ <;> omega
  have aux (x) (hx : x ∈ X) (y) (hy : y ∈ Y) : earlier j (pos D x) (pos D y) := by
    rw [← w]
    apply k.transfer (l hx) (u hy)
    cases o
    · exact h y hy x hx
    exact h x hx y hy
  cases j
  · exact placed_ahead (fun y hy x hx => aux _ hx _ hy)
  exact placed_ahead aux

def Mirrored (X Y Z W : Row) :=
  (Ahead X Y ∧ Ahead W Z) ∨ (Ahead Y X ∧ Ahead Z W)

lemma Mirrored.swap {Z W : Row} (h : Mirrored X Y Z W) : Mirrored Z W X Y :=
  h.symm.imp And.symm And.symm

lemma Mirrored.reverse {Z W : Row} (h : Mirrored X Y Z W) : Mirrored Y X W Z := Or.symm h

lemma Opposed.swap (v : Opposed D P Q) : Opposed D Q P := v.symm.imp And.symm And.symm

lemma clamped_order {X Y Z W : Row} {o : Bool} (l : P.ordered)
    (r : if o then Q.ordered else Q.rev.ordered)
    (m : Run D P.spine) (n : Run D Q.spine) (v : Opposed D P Q)
    (x : X ⊆ P.spine) (y : Y ⊆ P.spine) (z : Z ⊆ Q.spine) (w : W ⊆ Q.spine)
    (a : Ahead X Y) (b : sideOrder o Z W) :
    Mirrored (placed D X) (placed D Y) (placed D Z) (placed D W) := by
  have g : earlier o Q.b Q.c := by
    cases o
    · exact (show Q.rev.ordered from r).2.1
    exact (show Q.ordered from r).2.1
  rcases v with ⟨p,q⟩|⟨p,q⟩
  · exact .inl ⟨place_dir (o:=true) (j:=true) m l.2.1 p x y a,
      place_dir (j:=false) n g q z w b⟩
  exact .inr ⟨place_dir (o:=true) (j:=false) m l.2.1 p x y a,
    place_dir (j:=true) n g q z w b⟩
end CycleLengths.Arrangement
