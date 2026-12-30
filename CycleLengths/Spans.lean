import CycleLengths.RowPartition
namespace CycleLengths.Arrangement
open Finset Mesh Shorten
variable {ι κ α : Type*} [DecidableEq κ] {S : Finset ι} {A : ι → κ} {x y : ι → ℕ}
    {i j : ι} {a b : κ} {z n r : ℕ} {X Y U V : Row}

def spanAt (S : Finset ι) (A : ι → κ) (x : ι → ℕ) (a : κ) :=
  (part S A a).biUnion (fun i => (part S A a).biUnion fun j => Icc (x i) (x j))

lemma mem_span : z ∈ spanAt S A x a ↔
    ∃ i ∈ S, ∃ j ∈ S, A i=a ∧ A j=a ∧ x i ≤ z ∧ z ≤ x j := by
  simp only [spanAt,mem_biUnion,part,mem_filter,mem_Icc]
  constructor
  · rintro ⟨i,⟨hi,u⟩,j,⟨hj,v⟩,m⟩;exact ⟨i,hi,j,hj,u,v,m⟩
  rintro ⟨i,hi,j,hj,u,v,m⟩;exact ⟨i,⟨hi,u⟩,j,⟨hj,v⟩,m⟩

lemma span_self (A : ι → κ) (x : ι → ℕ) (h : i ∈ S) : x i ∈ spanAt S A x (A i) :=
  mem_span.mpr ⟨i,h,i,h,rfl,rfl,le_rfl,le_rfl⟩

lemma span_solid (S : Finset ι) (A : ι → κ) (x : ι → ℕ) (a : κ) : Solid (spanAt S A x a) := by
  intro p hp q hq t ht
  obtain ⟨i,hi,_,_,e,_,l,_⟩ := mem_span.mp hp
  obtain ⟨_,_,j,hj,_,u,_,g⟩ := mem_span.mp hq
  exact mem_span.mpr ⟨i,hi,j,hj,e,u,l.trans (mem_Icc.mp ht).1,(mem_Icc.mp ht).2.trans g⟩

lemma span_piece (v : ∀ i ∈ S, x i ≤ n) (h : a ∈ S.image A) : Piece n (spanAt S A x a) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  refine ⟨⟨_,span_self _ _ hi⟩,span_solid _ _ _ _,?_⟩
  intro t ht
  obtain ⟨_,_,j,hj,_,_,_,g⟩ := mem_span.mp ht
  exact mem_range.mpr (Nat.lt_succ_of_le (g.trans (v _ hj)))

lemma span_sub [DecidableEq α] {B : ι → α} {t : α}
    (s : ∀ i ∈ S, A i=a → B i=t) : spanAt S A x a ⊆ spanAt S B x t := by
  intro z hz
  obtain ⟨i,hi,j,hj,m,k,p⟩ := mem_span.mp hz
  exact mem_span.mpr ⟨i,hi,j,hj,s _ hi m,s _ hj k,p⟩

lemma span_ahead (v : ∀ i ∈ S, ∀ j ∈ S, A i=a → A j=b → x i<y j) :
    Ahead (spanAt S A x a) (spanAt S A y b) := by
  intro i hi j hj
  obtain ⟨_,_,k,hk,_,p,_,l⟩ := mem_span.mp hi
  obtain ⟨u,hu,_,_,q,_,g,_⟩ := mem_span.mp hj
  exact (l.trans_lt (v _ hk _ hu p q)).trans_le g

def Far (X Y : Row) := Ahead X Y ∨ Ahead Y X

omit [DecidableEq κ] in
lemma Far.symm (h : Far X Y) : Far Y X := Or.symm h

omit [DecidableEq κ] in
lemma Far.dis (h : Far X Y) : Disjoint X Y := h.elim Ahead.dis (fun t => t.dis.symm)

omit [DecidableEq κ] in
lemma Ahead.sub (h : Ahead X Y) (l : U ⊆ X) (r : V ⊆ Y) : Ahead U V :=
  fun _ a _ b => h _ (l a) _ (r b)

omit [DecidableEq κ] in
lemma Far.sub (h : Far X Y) (l : U ⊆ X) (r : V ⊆ Y) : Far U V :=
  h.imp (fun t => t.sub l r) (fun t => t.sub r l)

omit [DecidableEq κ] in
lemma solid_order (u : Solid X) (v : Solid Y) (s : Disjoint X Y) : Far X Y := by
  by_cases h : Ahead X Y
  · exact .inl h
  unfold Ahead at h
  push_neg at h
  obtain ⟨a,ha,b,hb,t⟩ := h
  refine .inr ?_
  intro c hc d hd
  by_contra! r
  by_cases e : b ≤ d
  · exact disjoint_left.mp s hd (v _ hb _ hc (mem_Icc.mpr ⟨e,r⟩))
  exact disjoint_left.mp s (u _ hd _ ha (mem_Icc.mpr ⟨le_of_not_ge e,t⟩)) hb

omit [DecidableEq κ] in
lemma Solid.mark_free {M : Row} (land : ∀ i ∈ X, i ∉ M) : Disjoint X M :=
  disjoint_left.mpr fun _ h => land _ h
end CycleLengths.Arrangement
