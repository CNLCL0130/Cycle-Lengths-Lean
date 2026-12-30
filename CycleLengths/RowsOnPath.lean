import CycleLengths.KeepArrows
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}
variable {i j : Tile} {k u z : ℕ} {W B S N : Row} {I : Finset Row} {J K : Tile → Row}
variable {α : Type*} {Γ : SimpleGraph α} {P₀ : Segment Γ n} {Y₀ : Row}

def LeavesZero (A : Finset Tile) (I : Finset Row) (J K : Tile → Row) :=
  (∀ X ∈ I, 0 ∉ X) ∧ ∀ i ∈ A, 0 ∉ J i ∧ 0 ∉ K i

lemma Reordered.patch (b : Reordered D A L R J K W) (h : i ∈ A) :
    patch J K i=placed D (patch L R i) := by
  unfold CycleLengths.Arrangement.patch
  rw [placed_union]
  rcases b.choice _ h with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c]
  exact union_comm _ _

lemma Reordered.zero (b : Reordered D A L R J K W) (r : Reroute P₀ D)
    (h : LeavesZero A I L R) : LeavesZero A (I.image (placed D)) J K := by
  constructor
  · intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    exact placed_nozero r (h.1 _ hy)
  intro i hi
  obtain ⟨x,y⟩ := h.2 _ hi
  have u := placed_nozero r x
  have v := placed_nozero r y
  rcases b.choice _ hi with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c] <;> exact ⟨by assumption,by assumption⟩

lemma Intact.live_in (k : Intact (n+1) W D) (x : Piece n X) (u : Disjoint X W) :
    ∀ y ∈ X, y ∈ D := fun _ h => k.mem _ (mem_range.mp (x.fit h)) (disjoint_left.mp u h)

theorem rows_on_path (v : Raw n w T f M Z C L R U V O) (s : A ⊆ Z.image C)
    (y : WindowsFor n u T f B W A L R S I) (le : u ≤ 2*w)
    (b : Reordered D A L R J K W) (k : Intact (n+1) W D)
    (g : Reroute (basePath n E) D) (skip : Skips T f)
    (r : Reroute P₀ D) (wire : Wired P₀ T f) :
    let Y := longKept Z C A ∪ S
    (∀ x ∈ Y, x ∈ D) ∧ Scheme r.path (placed D (spare Y f E)) (2*w) (I.image (placed D)) A J K Prod.fst := by
  let Y := longKept Z C A ∪ S
  obtain ⟨cover,pc,sc,sub⟩ := WindowsFor.account v s y
  have single (X) (hx : X ∈ I) : Run D X := by
    obtain ⟨a,_,c,_⟩ := y.part _ hx
    exact k.run a.solid a.fit c
  have both (i) (hi : i ∈ A) : ∀ x ∈ patch L R i, x ∈ D := by
    obtain ⟨l,m,_⟩ := v.pairs _ (s hi)
    obtain ⟨p,q⟩ := b.free _ hi
    intro x h
    exact (mem_union.mp h).elim (Intact.live_in k l p _) (Intact.live_in k m q _)
  have all (x) (h : x ∈ carpet A L R) : x ∈ D := by
    obtain ⟨_,hi,z⟩ := mem_biUnion.mp h
    exact both _ hi _ z
  refine ⟨?_,b.nested,?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases cover x hx with a|⟨t,ht,m⟩
    · exact all _ a
    exact (single _ ht).mem _ m
  · intro i hi
    obtain ⟨j,l,m⟩ := b.part i hi
    obtain ⟨x,z,_,_,a,c⟩ := v.pairs i (s hi)
    obtain ⟨h₁,h₂⟩ := b.free i hi
    have d₁ := Intact.live_in k x h₁
    have d₂ := Intact.live_in k z h₂
    refine ⟨j,l,m,?_,?_,?_⟩
    · have cl : #(placed D (L i)) ≤ w := card_image_le.trans
        ((Nat.le_add_right _ _).trans a)
      have cr : #(placed D (R i)) ≤ w := card_image_le.trans
        ((Nat.le_add_right _ _).trans c)
      rcases b.choice _ hi with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> omega
    · rw [show J i ∪ K i=placed D (patch L R i) from b.patch hi]
      exact place_support g skip sub (both _ hi) (pc _ hi) r wire
    obtain ⟨i₁,hi₁,i₂,hi₂,e⟩ := v.connects (s hi) d₁ d₂ r wire
    rcases b.choice _ hi with ⟨a',b'⟩|⟨a',b'⟩ <;> rw [a',b']
    · exact ⟨_,hi₁,_,hi₂,e⟩
    exact ⟨_,hi₂,_,hi₁,e.symm⟩
  · intro X hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have l := single z hz
    obtain ⟨j,t,_⟩ := y.part z hz
    exact ⟨placed_piece l j.ne,card_image_le.trans (t.trans le),
      place_support g skip sub l.mem (sc z hz) r wire⟩
  · intro X hx X' hx' ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx'
    exact placed_dis (single _ hp).mem (single _ hq).mem
      (y.separate _ hp _ hq (fun e => ne (congrArg (placed D) e)))
  · intro i hi X hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have u : patch L R i ⊆ carpet A L R := fun _ m => mem_biUnion.mpr ⟨_,hi,m⟩
    apply disjoint_union_right.mp
    rw [show J i ∪ K i=placed D (patch L R i) from b.patch hi]
    exact placed_dis (single _ hz).mem (both _ hi) ((y.part _ hz).2.2.2.mono_right u)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  rcases cover j (mem_filter.mp hj).1 with z|⟨z,hz,l⟩
  · obtain ⟨i,hi,m⟩ := mem_biUnion.mp z
    refine .inr ⟨i,hi,?_⟩
    rw [show J i ∪ K i=placed D (patch L R i) from b.patch hi]
    exact mem_image_of_mem _ m
  exact .inl ⟨_,mem_image_of_mem _ hz,mem_image_of_mem _ l⟩
end CycleLengths.Arrangement
