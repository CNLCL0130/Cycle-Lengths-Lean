import CycleLengths.FindTriples
namespace CycleLengths.Shorten
open Finset Mesh
variable {U V : Row} {L M R S A B C D : List ℕ} {x : ℕ}

def inside (U : Row) (L : List ℕ) := ∀ x ∈ L, x ∈ U
def outside (U : Row) (L : List ℕ) := ∀ x ∈ L, x ∉ U

/-- Two paths with common exterior. Hidden runs in the two lists may
differ in their lengths, but each must be nonempty. -/
inductive Vary (U : Row) : List ℕ → List ℕ → Prop
  | same (L) : Vary U L L
  | within {L M} (a : L ≠ []) (b : M ≠ []) (u : inside U L) (v : inside U M) : Vary U L M
  | join {L M R S} (p : Vary U L M) (q : Vary U R S) : Vary U (L++R) (M++S)

lemma Vary.rev (v : Vary U L M) : Vary U L.reverse M.reverse := by
  induction v with
  | same => exact .same _
  | within a b p q =>
    exact .within (by simpa using a) (by simpa using b) (by simpa [inside] using p) (by simpa [inside] using q)
  | join _ _ ih jh =>
    rw [List.reverse_append,List.reverse_append]
    exact jh.join ih

lemma Vary.enlarge (v : Vary U L M) (s : U ⊆ V) : Vary V L M := by
  induction v with
  | same => exact .same _
  | within a b u w => exact .within a b (fun _ h => s (u _ h)) (fun _ h => s (w _ h))
  | join _ _ ih jh => exact ih.join jh

lemma Vary.symm (v : Vary U L M) : Vary U M L := by
  induction v with
  | same => exact .same _
  | within a b u w => exact .within b a w u
  | join _ _ ih jh => exact ih.join jh

lemma Vary.rigid (v : Vary U L M) (h : outside U L) : L=M := by
  induction v with
  | same => rfl
  | @within L M a _ u _ =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil L a
    exact False.elim (h _ hx (u _ hx))
  | join _ _ ih jh =>
    rw [ih (fun _ p => h _ (List.mem_append_left _ p)),jh (fun _ p => h _ (List.mem_append_right _ p))]

lemma Vary.split_aux (v : Vary U L M) (hx : x ∉ U) (e : L=A++x::B) :
    ∃ C D, M=C++x::D ∧ Vary U A C ∧ Vary U B D := by
  induction v generalizing A B with
  | same => exact ⟨_,_,e,.same _,.same _⟩
  | within _ _ u _ =>
    rw [e] at u
    exact False.elim (hx (u x (by simp)))
  | @join L M R S p q ih jh =>
    rcases List.append_eq_append_iff.mp e with ⟨E,rfl,g⟩|⟨E,g,h⟩
    · obtain ⟨C,D,w,a,b⟩ := jh g
      exact ⟨M++C,D,by rw [w,List.append_assoc],p.join a,b⟩
    rcases List.append_eq_cons_iff.mp h.symm with ⟨rfl,w⟩|⟨T,w,rfl⟩
    · rw [List.append_nil] at g
      obtain ⟨C,D,y,a,b⟩ := jh (A:=[]) (by simpa using w)
      have l := a.rigid (by simp [outside])
      rw [← l,List.nil_append] at y
      exact ⟨M,D,by rw [y],g ▸ p,b⟩
    rw [w] at g
    obtain ⟨C,D,y,a,b⟩ := ih g
    exact ⟨C,D++S,by rw [y,List.append_assoc];rfl,a,b.join q⟩

lemma Vary.split (v : Vary U (A++x::B) M) (hx : x ∉ U) :
    ∃ C D, M=C++x::D ∧ Vary U A C ∧ Vary U B D := v.split_aux hx rfl

lemma Vary.extract (v : Vary U (A++L++B) M) (ne : L ≠ []) (h : outside U L) :
    ∃ C D, M=C++L++D ∧ Vary U A C ∧ Vary U B D := by
  induction L generalizing A M with
  | nil => contradiction
  | cons x L ih =>
    have a : x ∉ U := h _ (by simp)
    have b : outside U L := fun _ e => h _ (List.mem_cons_of_mem _ e)
    rw [List.append_assoc,List.cons_append] at v
    obtain ⟨C,D,rfl,p,q⟩ := v.split a
    cases L with
    | nil => exact ⟨C,D,by simp,p,q⟩
    | cons y L =>
      obtain ⟨E,F,w,g,t⟩ := ih (A:=[]) (M:=D) (by simpa using q) (by simp) b
      have e := g.rigid (by simp [outside])
      rw [← e,List.nil_append] at w
      exact ⟨C,F,by rw [w];simp,p,t⟩
end CycleLengths.Shorten
