import CycleLengths.MarkedEstimates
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

def originalLine (C : RingOrder G (n+1)) : Segment G n where
  v := C.v
  inj i j a b := C.inj i j (Nat.lt_succ_of_le a) (Nat.lt_succ_of_le b)
  edge i a := by
    have h := C.edge i (by omega)
    rwa [Nat.mod_eq_of_lt (by omega : i+1<n+1)] at h

lemma original_closes (C : RingOrder G (n+1)) : Closes (originalLine C) := by
  have h := C.edge n (by omega)
  rw [Nat.mod_self] at h
  exact h.symm

def stepEdge (N : List ℕ) (i : ℕ) := edge (entry N i) (entry N (i+1))
def Seen (N : List ℕ) (x e : Edge) :=
  ∃ i, left x ≤ i ∧ i<right x ∧ stepEdge N i=e
def StrictlyOld (N : List ℕ) (E : LinksSet) (x : Edge) :=
  ∀ e, Seen N x e → e ∉ E

lemma read_inj (v : N.Nodup) (l : i<N.length) (r : j<N.length)
    (e : entry N i=entry N j) : i=j :=
  (pos_entry v l).symm.trans ((congrArg (pos N) e).trans (pos_entry v r))

lemma step_unique (v : N.Nodup) (l : i<N.length-1) (r : j<N.length-1)
    (e : stepEdge N i=stepEdge N j) : i=j := by
  rcases edge_eq.mp e with ⟨a,_⟩|⟨a,b⟩
  · exact read_inj v (by omega) (by omega) a
  have := read_inj v (by omega) (by omega) a
  have := read_inj v (by omega) (by omega) b
  omega

structure TriplePack (S : Finset Edge) (N : List ℕ) : Prop where
  fit : ∀ a ∈ S, right a ≤ N.length-1
  len : ∀ a ∈ S, right a=left a+3
  separate : Pack left right S
  simple : N.Nodup

lemma TriplePack.unique (w : TriplePack S N) (u : i₀ ∈ S) (v : j₀ ∈ S)
    (x : Seen N i₀ e) (y : Seen N j₀ e) : i₀=j₀ := by
  obtain ⟨i,a,b,rfl⟩ := x
  obtain ⟨j,l,r,t⟩ := y
  have := step_unique w.simple (r.trans_le (w.fit _ v)) (b.trans_le (w.fit _ u)) t
  by_contra ne
  have := w.separate _ u _ v ne
  omega

lemma TriplePack.drop (w : TriplePack S N) (E : LinksSet) :
    ∃ H ⊆ S, (∀ x ∈ H, StrictlyOld N E x) ∧ #S ≤ #H+#E := by
  classical
  let H := S.filter (StrictlyOld N E)
  have sub : H ⊆ S := filter_subset _ _
  have bad (x) (hx : x ∈ S \ H) : ∃ e, Seen N x e ∧ e ∈ E := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    have u : ¬StrictlyOld N E x := fun z => b (mem_filter.mpr ⟨a,z⟩)
    unfold StrictlyOld at u
    push_neg at u
    exact u
  choose! f use mem using bad
  have low : #(S \ H) ≤ #E := by
    apply card_le_card_of_injOn f (fun _ h => mem _ h)
    intro i h j m e
    exact w.unique (mem_sdiff.mp h).1 (mem_sdiff.mp m).1 (use _ h) (e ▸ use _ m)
  exact ⟨H,sub,fun _ h => (mem_filter.mp h).2,by have := card_sdiff_add_card_eq_card sub;omega⟩
end CycleLengths.Cutting
