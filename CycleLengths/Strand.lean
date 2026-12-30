import CycleLengths.InstallPass
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n a b c d i j k l : ℕ} {P : Segment G n}
  {L M : List ℕ} {U W H : ℕ → Prop}

def indexGraph (P : Segment G n) := G.comap P.v

def Strand (P : Segment G n) (a b k : ℕ) (U : ℕ → Prop) :=
  ∃ L, Strip P a b L ∧ L.Nodup ∧ L.length=k ∧ ∀ x ∈ L, U x

lemma Strand.relax (s : Strand P a b k U) (e : k=l) (m : ∀ x, U x → W x) :
    Strand P a b l W := by
  obtain ⟨L,t,n,u,v⟩ := s
  exact ⟨L,t,n,u.trans e,fun _ h => m _ (v _ h)⟩

lemma Strand.rev (s : Strand P a b k U) : Strand P b a k U := by
  obtain ⟨L,t,n,u,v⟩ := s
  exact ⟨L.reverse,t.rev,(List.reverse_perm _).nodup_iff.mpr n,by rw [List.length_reverse,u],
    fun _ h => v _ (List.mem_reverse.mp h)⟩

lemma Strand.connect (s : Strand P a b k U) (e : G.Adj (P.v b) (P.v c)) (t : Strand P c d l W)
    (dis : ∀ x, U x → W x → False) : Strand P a d (k+l) (fun x => U x ∨ W x) := by
  obtain ⟨L,u,p,y,g⟩ := s
  obtain ⟨M,v,q,z,h⟩ := t
  refine ⟨L++M,u.connect e v,List.nodup_append.mpr ⟨p,q,List.disjoint_left.mpr
    (fun x hx hy => dis x (g _ hx) (h _ hy))⟩,by rw [List.length_append,y,z],?_⟩
  intro x hx
  exact (List.mem_append.mp hx).imp (g x) (h x)

lemma Strand.extend (s : Strand P a b k U) (e : G.Adj (P.v b) (P.v c)) (t : Strand P c d l W)
    (dis : ∀ x, U x → W x → False) (left : ∀ x, U x → H x) (right : ∀ x, W x → H x) :
    Strand P a d (k+l) H :=
  (s.connect e t dis).relax rfl (fun x h => h.elim (left x) (right x))

lemma Strand.of_walk {w : (indexGraph P).Walk a b} (path : w.IsPath) (len : w.length=k)
    (use : ∀ x ∈ w.support, U x) : Strand P a b (k+1) U := by
  refine ⟨w.support,⟨?_,?_,w.chain'_adj_support⟩,path.support_nodup,
    by rw [Walk.length_support,len],use⟩
  · rw [List.head?_eq_head (by simp),w.head_support]
  rw [List.getLast?_eq_getLast (by simp),w.getLast_support]

lemma Strand.joined {X : Segment (indexGraph P) a} {Y : Segment (indexGraph P) b}
    (h : k ∈ X.joined Y) (x : ∀ i ≤ a, U (X.v i)) (y : ∀ j ≤ b, U (Y.v j)) :
    Strand P (X.v 0) (Y.v 0) (k+1) U := by
  classical
  obtain ⟨_,w,path,len,s⟩ := mem_filter.mp h
  apply Strand.of_walk path len
  intro z hz
  rcases s _ hz with ⟨i,u,rfl⟩|⟨j,u,rfl⟩
  · exact x i u
  exact y j u

lemma Strip.unwrap (s : Strip P a b L) (size : 3 ≤ L.length) :
    ∃ M, L=[a]++M++[b] ∧ Pass P a b M := by
  obtain ⟨D,rfl⟩ := List.head?_eq_some_iff.mp s.first
  have t : D ≠ [] := by intro e;simp [e] at size
  obtain ⟨i,L,rfl⟩ := List.exists_cons_of_ne_nil t
  have last := s.last
  have u : L ≠ [] := by intro e;simp [e] at size
  have eq : (i::L).getLast?=some b := by simpa using last
  have v : L.getLast?=some b := by cases L with
    | nil => contradiction
    | cons j R => exact eq
  obtain ⟨T,rfl⟩ := List.getLast?_eq_some_iff.mp v
  let M := i::T
  have c : List.Chain' (fun i j => G.Adj (P.v i) (P.v j)) ([a]++M++[b]) := s.links
  have z : M ≠ [] := by simp [M]
  refine ⟨M,rfl,i,M.getLast z,?_,⟨rfl,List.getLast?_eq_getLast z,
    c.left_of_append.right_of_append⟩,?_⟩
  · exact (List.chain'_cons.mp s.links).1
  exact (List.chain'_append.mp c).2.2 _ (by rw [List.getLast?_append,List.getLast?_eq_getLast z];rfl)
    _ (by rfl)

lemma Strand.toPass (s : Strand P a b k U) (size : 3 ≤ k)
    (sub : ∀ x, U x → x ≠ a → x ≠ b → x ∈ L) :
    ∃ M, M.Nodup ∧ M ⊆ L ∧ Pass P a b M ∧ M.length+2=k := by
  obtain ⟨T,t,g,rfl,w⟩ := s
  obtain ⟨M,rfl,v⟩ := t.unwrap size
  obtain ⟨x,_,y⟩ := List.nodup_append.mp g
  obtain ⟨_,z,u⟩ := List.nodup_append.mp x
  refine ⟨M,z,?_,v,by simp⟩
  intro i hi
  apply sub i (w i (by simp [hi]))
  · intro e
    exact List.disjoint_left.mp u (by simp [e] : i ∈ [a]) hi
  intro e
  exact List.disjoint_left.mp y (List.mem_append_right _ hi) (by simp [e])
end CycleLengths.Shorten
