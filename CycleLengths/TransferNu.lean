import CycleLengths.OldTriples
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G (n+1)} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

variable {p q : ℕ → ℕ}

variable {F : C.Forest} {A B : Row}

open Segment (Edge left right Threes)
variable {S H : Finset Edge} {i₀ j₀ e : Edge}

lemma TriplePack.retained (w : TriplePack S N) (v : Reroute (basePath n E) N)
    (u : Reroute (originalLine C) N) (big : 15 ≤ n+1) (c : S ⊆ u.path.chords)
    (sub : H ⊆ S) (old : ∀ x ∈ H, StrictlyOld N E x) :
    C.Many (H.image (onCircle N)) ∧ #(H.image (onCircle N))=#H := by
  have dis (i) (hi : i ∈ H) (j) (hj : j ∈ H) (ne : i ≠ j) :
      Disjoint (Ed (n+1) (onCircle N i)) (Ed (n+1) (onCircle N j)) := by
    apply disjoint_left.mpr
    intro t a b
    exact ne (w.unique (sub hi) (sub hj) ((w.arc v (sub hi) (old _ hi)).2.2 _ a)
      ((w.arc v (sub hj) (old _ hj)).2.2 _ b))
  refine ⟨⟨?_,?_⟩,card_image_of_injOn ?_⟩
  · intro i hi j hj ne
    obtain ⟨x,a,rfl⟩ := mem_image.mp hi
    obtain ⟨y,b,rfl⟩ := mem_image.mp hj
    exact dis _ a _ b (fun e => ne (congrArg _ e))
  · intro i h
    obtain ⟨x,a,rfl⟩ := mem_image.mp h
    obtain ⟨l,b,_⟩ := w.arc v (sub a) (old _ a)
    refine ⟨⟨by omega,by exact Nat.one_pos,big,?_⟩,rfl⟩
    let p := src (onCircle N x)
    change G.Adj (C.v p) (C.v ((p+3)%(n+1)))
    change p+3 ≤ n at l
    rw [Nat.mod_eq_of_lt (by omega)]
    have y : G.Adj (C.v (entry N (left x))) (C.v (entry N (right x))) :=
      (Segment.valid x (c (sub a))).2.2
    rcases b with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] at y
    · exact y
    exact y.symm
  intro i hi j hj eq
  by_contra ne
  have z := dis _ hi _ hj ne
  rw [eq] at z
  have t : (Ed (n+1) (onCircle N j)).Nonempty :=
    ⟨_,mem_image_of_mem _ (mem_range.mpr (Nat.succ_pos (2*wt (onCircle N j))))⟩
  obtain ⟨x,u⟩ := t
  exact disjoint_left.mp z u u

theorem transfer_nu (v : Reroute (basePath n E) N)
    (u : Reroute (originalLine C) N) (big : 15 ≤ n+1) :
    ∃ A, C.Many A ∧ Segment.nu u.path.chords ≤ #A+#E := by
  obtain ⟨S,⟨sub,dis,len⟩,e⟩ := Segment.nu_realized u.path.chords
  have p : TriplePack S N := ⟨fun x h => (Segment.valid _ (sub h)).2.1,len,dis,u.simple⟩
  obtain ⟨H,a,b,c⟩ := p.drop E
  obtain ⟨m,k⟩ := p.retained v u big sub a b
  exact ⟨_,m,by rwa [k,← e]⟩
end CycleLengths.Cutting
