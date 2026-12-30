import CycleLengths.ThreeSteps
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

def onCircle (N : List ℕ) (x : Edge) : Arc :=
  (min (entry N (left x)) (entry N (right x)),1)

lemma triple_order {i j k l : ℕ}
    (a : apart i j=1) (b : apart j k=1) (c : apart k l=1) (u : i ≠ k) (v : j ≠ l) :
    (j=i+1 ∧ k=i+2 ∧ l=i+3) ∨ (k=l+1 ∧ j=l+2 ∧ i=l+3) := by
  unfold apart at a b c;omega

lemma TriplePack.straight (w : TriplePack S N) (v : Reroute (basePath n E) N)
    (a : i₀ ∈ S) (o : StrictlyOld N E i₀) :
    let x := left i₀
    let y := right i₀
    (entry N (x+1)=entry N x+1 ∧ entry N (x+2)=entry N x+2 ∧ entry N y=entry N x+3) ∨
    (entry N (x+2)=entry N y+1 ∧ entry N (x+1)=entry N y+2 ∧ entry N x=entry N y+3) := by
  let x := left i₀
  have l := w.len _ a
  have r := w.fit _ a
  have h (i) (p : x ≤ i) (q : i<right i₀) : apart (entry N i) (entry N (i+1))=1 :=
    (v.path.edge i (q.trans_le r)).2.resolve_right (o _ ⟨i,p,q,rfl⟩)
  dsimp only
  rw [l]
  unfold x at h
  apply triple_order (h _ le_rfl (by omega)) (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
  · exact fun e => by have := read_inj w.simple (by omega) (by omega) e;omega
  exact fun e => by have := read_inj w.simple (by omega) (by omega) e;omega

lemma TriplePack.arc (w : TriplePack S N) (v : Reroute (basePath n E) N)
    (a : i₀ ∈ S) (o : StrictlyOld N E i₀) :
    let p := src (onCircle N i₀)
    p+3 ≤ n ∧ (entry N (left i₀)=p ∧ entry N (right i₀)=p+3 ∨
      entry N (left i₀)=p+3 ∧ entry N (right i₀)=p) ∧
    ∀ j ∈ Ed (n+1) (onCircle N i₀), Seen N i₀ (edge j (j+1)) := by
  have l := w.len _ a
  have r := w.fit _ a
  have b := v.fit _ (entry_mem (v.index _ r))
  have c := v.fit _ (entry_mem (v.index (left i₀) (by omega)))
  have s := w.straight v a o
  simp only [src,onCircle]
  refine ⟨by omega,by omega,?_⟩
  intro j m
  obtain ⟨x,h,rfl⟩ := mem_image.mp m
  change x ∈ range 3 at h
  have t := mem_range.mp h
  simp only [src,rot]
  rw [Nat.mod_eq_of_lt (by omega)]
  rcases s with ⟨a₁,a₂,a₃⟩|⟨a₁,a₂,a₃⟩
  · refine ⟨left i₀+x,by omega,by omega,?_⟩
    rw [stepEdge,edge_eq]
    left
    interval_cases x <;> try simp only [Nat.add_zero,Nat.add_assoc,Nat.reduceAdd,← l]
    all_goals omega
  refine ⟨left i₀+(2-x),by omega,by omega,?_⟩
  rw [stepEdge,edge_eq]
  right
  interval_cases x <;> try simp only [Nat.reduceSub,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd,← l]
  all_goals omega
end CycleLengths.Cutting
