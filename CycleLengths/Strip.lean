import CycleLengths.Reflect
namespace CycleLengths.Shorten
open Finset SimpleGraph Mesh
variable {V : Type*} {G : SimpleGraph V} {n a b c d x i : ℕ} {P : Segment G n}
  {L M : List ℕ}

def block (a b : ℕ) := List.range' a (b-a+1)

lemma block_length (a b : ℕ) : (block a b).length=b-a+1 := List.length_range'

lemma block_mem (l : a ≤ b) : x ∈ block a b ↔ a ≤ x ∧ x ≤ b := by
  rw [block,List.mem_range']
  simp only [one_mul]
  constructor
  · rintro ⟨i,hi,rfl⟩;omega
  intro h
  exact ⟨x-a,by omega,by omega⟩

lemma block_nodup (a b : ℕ) : (block a b).Nodup := List.nodup_range' _ (by decide)

lemma block_toFinset (l : a ≤ b) : (block a b).toFinset=Icc a b := by
  ext;rw [List.mem_toFinset,block_mem l,mem_Icc]

lemma block_get (hi : i < (block a b).length) : (block a b)[i]=a+i := by
  simp [block,List.getElem_range']

structure Strip (P : Segment G n) (a b : ℕ) (L : List ℕ) : Prop where
  first : L.head?=some a
  last : L.getLast?=some b
  links : L.Chain' (fun i j => G.Adj (P.v i) (P.v j))

lemma Strip.rev (w : Strip P a b L) : Strip P b a L.reverse :=
  ⟨List.head?_reverse.trans w.last,List.getLast?_reverse.trans w.first,
    List.chain'_reverse.mpr (w.links.imp fun _ _ e => G.symm e)⟩

lemma Strip.connect (w : Strip P a b L) (e : G.Adj (P.v b) (P.v c))
    (v : Strip P c d M) : Strip P a d (L ++ M) := by
  refine ⟨by rw [List.head?_append,w.first];rfl,by rw [List.getLast?_append,v.last];rfl,
    w.links.append v.links ?_⟩
  simp only [w.last,v.first,Option.mem_def,Option.some.injEq]
  rintro _ rfl _ rfl
  exact e

lemma straight (P : Segment G n) (l : a ≤ b) (u : b ≤ n) : Strip P a b (block a b) := by
  constructor
  · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by rw [block_length];omega),block_get,
      Nat.add_zero]
  · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by rw [block_length];omega),block_get,
      block_length,Nat.add_sub_cancel,Nat.add_sub_of_le l]
  apply List.chain'_iff_get.mpr
  intro i hi
  rw [block_length] at hi
  simp only [List.get_eq_getElem,block_get,← Nat.add_assoc]
  exact P.edge _ (by omega)

def entry (L : List ℕ) (i : ℕ) := L[i]?.getD 0
lemma entry_eq (hi : i < L.length) : entry L i=L[i] := by
  rw [entry,List.getElem?_eq_getElem hi];rfl
lemma entry_mem (hi : i < L.length) : entry L i ∈ L :=
  entry_eq hi ▸ List.getElem_mem hi

lemma Strip.start (s : Strip P a b L) : entry L 0=a := by
  rw [entry,← List.head?_eq_getElem?,s.first];rfl

lemma Strip.finish (s : Strip P a b L) : entry L (L.length-1)=b := by
  rw [entry,← List.getLast?_eq_getElem?,s.last];rfl

lemma Strip.long (s : Strip P a b L) : 0 < L.length := by
  obtain ⟨w,_⟩ := List.getElem?_eq_some_iff.mp (List.head?_eq_getElem?.symm.trans s.first)
  exact w

/-- A concrete new order with both endpoints and every vertex identified by its
old position. -/
structure Reroute (P : Segment G n) (L : List ℕ) : Prop where
  strip : Strip P 0 n L
  simple : L.Nodup
  fit : ∀ i ∈ L, i ≤ n

lemma Reroute.index (u : Reroute P L) (i) (h : i ≤ L.length-1) : i < L.length := by
  have := u.strip.long;omega

def Reroute.path (u : Reroute P L) : Segment G (L.length-1) where
  v i := P.v (entry L i)
  inj := by
    intro i j l r e
    have a := u.index _ l
    have b := u.index _ r
    have z := P.inj _ _ (u.fit _ (entry_mem a)) (u.fit _ (entry_mem b)) e
    rw [entry_eq a,entry_eq b] at z
    exact u.simple.getElem_inj_iff.mp z
  edge := by
    intro i hi
    have t := List.chain'_iff_get.mp u.strip.links i hi
    rw [entry_eq (by omega : i<L.length),entry_eq (by omega : i+1<L.length)]
    exact t
end CycleLengths.Shorten
