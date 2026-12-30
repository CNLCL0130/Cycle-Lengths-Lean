import CycleLengths.RowsOnPath
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {n w r t : ℕ} {F A : Finset Tile} {Z T M : Row} {f : ℕ → ℕ} {C : ℕ → Tile}
    {L R : Tile → Row} {U V : BoxName → Row} {O : BoxName → Bool} {x y : Tile → ℕ}
    {a b c d : Tile} {g h : BoxName} {P Q : Rail} {G H : Finset BoxName} {p q : BoxName → Rail}
    {D : List ℕ} {X Y : Row} {E : LinksSet}
variable {i j : Tile} {k u z : ℕ} {W B S N : Row} {I : Finset Row} {J K : Tile → Row}
variable {α : Type*} {Γ : SimpleGraph α} {P₀ : Segment Γ n} {Y₀ : Row}

def Original (D : List ℕ) (E : LinksSet) (i j : ℕ) :=
  (i+1<j ∨ j+1< i) ∧ edge (entry D i) (entry D j) ∈ E

lemma Original.symm {i j : ℕ} (a : Original D E i j) : Original D E j i :=
  ⟨a.1.symm,by rw [edge_symm];exact a.2⟩

def Witnesses (D : List ℕ) (E : LinksSet) (Y X : Row) :=
  ∀ i ∈ X, i ∈ Y → ∃ j ∈ X, Original D E i j

def Supplied (D : List ℕ) (E : LinksSet) (Y : Row) (I : Finset Row) (A : Finset Tile)
    (J K : Tile → Row) :=
  (∀ X ∈ I, Witnesses D E Y X) ∧
  ∀ i ∈ A, Witnesses D E Y (J i ∪ K i) ∧ ∃ x ∈ J i, ∃ y ∈ K i, Original D E x y

lemma original_pos (v : Reroute (basePath n E) D) (skip : Skips T f)
    {x y : ℕ} (m : x ∈ D) (l : y ∈ D) (a : UsesArrow T f x y) (b : edge x y ∉ E) :
    Original D (arrowsE T f) (pos D x) (pos D y) := by
  obtain ⟨i,h,e⟩ := a
  refine ⟨?_,by rw [read_pos m,read_pos l];exact mem_image.mpr ⟨_,h,e.symm⟩⟩
  have k := skip i h
  have u := skipped_edge v skip h (fun t => b (e ▸ t))
  rcases edge_eq.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have g := (miss_iff v.simple m l).mp u
    have z : pos D x ≠ pos D (f x) := fun e => by have := (List.idxOf_inj m l).mp e;omega
    unfold apart at g;omega
  have g := (miss_iff v.simple l m).mp u
  have z : pos D (f y) ≠ pos D y := fun e => by have := (List.idxOf_inj m l).mp e;omega
  unfold apart at g;omega

lemma original_inside (v : Reroute (basePath n E) D) (skip : Skips T f)
    (s : S ⊆ T) (y : ∀ x ∈ X, x ∈ D) (a : internal f S X) :
    Witnesses D (arrowsE T f) (placed D (spare S f E)) (placed D X) := by
  intro i hi he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨j,hj,e⟩ := mem_image.mp he
  have m := y x hx
  have eq : j=x := (List.idxOf_inj (List.idxOf_lt_length_iff.mp (e.trans_lt (pos_lt m))) m).mp e
  subst j
  obtain ⟨u,k⟩ := mem_filter.mp hj
  have h := a x hx u
  exact ⟨_,mem_image_of_mem _ h,original_pos v skip m (y _ h) ⟨_,s u,rfl⟩ k⟩

lemma Rail.inside.apart {i : ℕ} (s : P.inside X) (v : P.valid) (m : i ∈ X) :
    i ≠ P.a ∧ i ≠ P.b ∧ i ≠ P.c ∧ i ≠ P.d := by
  have := s i m
  simp only [valid,ordered,rev] at v
  omega

lemma Rig.free_link (v : Rig n t T f M G U V p q) (hg : g ∈ G)
    (c : (p g).inside X) {x y : ℕ} (a : x ∈ X) :
    edge x y ∉ wiring p q G := by
  intro h
  obtain ⟨j,hj,m⟩ := mem_biUnion.mp h
  have z := (v.contained hg).2.2.1 (c.sub a)
  have u : x ≠ (p j).a ∧ x ≠ (p j).b ∧ x ≠ (p j).c ∧ x ≠ (p j).d ∧ x ∉ V j := by
    by_cases e : g=j
    · subst j
      have l := c.apart (v.valid _ hg).1 a
      have r := disjoint_left.mp (v.sides.pieces _ hg).2.2.2.2.dis z
      tauto
    have b := disjoint_left.mp (v.other hg hj e) (mem_union_left _ z)
    have w : x ∉ U j := fun t => b (mem_union_left _ t)
    obtain ⟨a,b',c',d⟩ := (v.sits _ hj).1
    exact ⟨ne_of_mem_of_not_mem a w |>.symm,ne_of_mem_of_not_mem b' w |>.symm,
      ne_of_mem_of_not_mem c' w |>.symm,ne_of_mem_of_not_mem d w |>.symm,
      fun t => b (mem_union_right _ t)⟩
  obtain ⟨a₁,b₁,c₁,d₁⟩ := (v.sits _ hj).2
  simp only [ties,mem_insert,mem_singleton,edge_eq] at m
  rcases m with (⟨e,_⟩|⟨e,_⟩)|(⟨e,_⟩|⟨e,_⟩)|(⟨e,_⟩|⟨e,_⟩)|(⟨e,_⟩|⟨e,_⟩) <;>
    subst x <;> tauto
end CycleLengths.Arrangement
