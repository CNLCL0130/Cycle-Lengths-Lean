import CycleLengths.OuterTips
namespace CycleLengths.Shorten
open Finset Mesh
variable {L : List ℕ} {a b c d e k g h i j : ℕ} {l : Ports} {U X : Row}

def sectionAt (L : List ℕ) (a b : ℕ) := (List.range' a (b-a)).map (entry L)

lemma section_all (L) : sectionAt L 0 L.length=L := by
  apply List.ext_getElem (by simp [sectionAt])
  intro i _ hi
  simp only [sectionAt,List.getElem_map,List.getElem_range',one_mul,zero_add,entry_eq hi]

lemma section_join (L : List ℕ) (u : a ≤ b) (v : b ≤ c) :
    sectionAt L a b++sectionAt L b c=sectionAt L a c := by
  have e := List.range'_append_1 (s:=a) (m:=b-a) (n:=c-b)
  rw [Nat.add_sub_of_le u,show b-a+(c-b)=c-a by omega] at e
  rw [sectionAt,sectionAt,sectionAt,← List.map_append,e]

lemma section_head (L) (u : a<b) : (sectionAt L a b).head?=some (entry L a) := by
  rw [sectionAt,show b-a=b-a-1+1 by omega,List.range'_succ];rfl

lemma section_last (L) (u : a ≤ b) : (sectionAt L a (b+1)).getLast?=some (entry L b) := by
  rw [sectionAt,show b+1-a=b-a+1 by omega,List.range'_1_concat,Nat.add_sub_of_le u]
  simp

lemma section_mem : i ∈ sectionAt L a b ↔ ∃ j, a ≤ j ∧ j<b ∧ entry L j=i := by
  simp only [sectionAt,List.mem_map,List.mem_range',one_mul]
  constructor
  · rintro ⟨_,⟨j,t,rfl⟩,e⟩
    exact ⟨_,by omega,by omega,e⟩
  rintro ⟨j,x,y,e⟩
  exact ⟨_,⟨j-a,by omega,by omega⟩,e⟩

def gapAt (L : List ℕ) (a b : ℕ) := sectionAt L (pos L a+1) (pos L b)

lemma gap_mem (lb : b ∈ L) (w : L.Nodup) :
    i ∈ gapAt L a b ↔ i ∈ L ∧ pos L a<pos L i ∧ pos L i<pos L b := by
  rw [gapAt,section_mem]
  constructor
  · rintro ⟨j,l,t,rfl⟩
    have e := t.trans (pos_lt lb)
    rw [pos_entry w e]
    exact ⟨entry_mem e,l,t⟩
  rintro ⟨m,u,v⟩
  exact ⟨_,u,v,read_pos m⟩

lemma Run.gap (s : Run L X) (x : a ∈ X) (y : b ∈ X) : inside X (gapAt L a b) := by
  intro i hi
  obtain ⟨j,l,t,rfl⟩ := section_mem.mp hi
  exact (s.between x y (by omega) t.le).1

lemma Run.closed (s : Run L X) (x : a ∈ X) (y : b ∈ X) :
    inside X (a::gapAt L a b++[b]) := by
  intro i hi
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (rfl|h)|rfl
  · exact x
  · exact s.gap x y _ h
  exact y

def gapsAt (L : List ℕ) (l : Ports) :=
  gapAt L l.a l.d++gapAt L l.e l.f++gapAt L l.g l.h

def InLine (L : List ℕ) (l : Ports) :=
  l.a ∈ L ∧ l.d ∈ L ∧ l.e ∈ L ∧ l.f ∈ L ∧ l.g ∈ L ∧ l.h ∈ L ∧
  pos L l.a < pos L l.d ∧ pos L l.d < pos L l.e ∧ pos L l.e < pos L l.f ∧
  pos L l.f < pos L l.g ∧ pos L l.g < pos L l.h

theorem InLine.decompose (v : InLine L l) :
    ∃ A B C D, L=parts A (gapAt L l.a l.d) B (gapAt L l.e l.f) C (gapAt L l.g l.h) D ∧
      Faces l A B C D := by
  obtain ⟨p,q,x,y,z,t,a,b,c,d,e⟩ := v
  have u := pos_lt t
  refine ⟨sectionAt L 0 (pos L l.a+1),sectionAt L (pos L l.d) (pos L l.e+1),
    sectionAt L (pos L l.f) (pos L l.g+1),sectionAt L (pos L l.h) L.length,?_,?_⟩
  · unfold parts gapAt
    rw [section_join _ (Nat.zero_le _) a,section_join _ (Nat.zero_le _) (b.trans (Nat.lt_succ_self _)).le,
      section_join _ (Nat.zero_le _) c,section_join _ (Nat.zero_le _) (d.trans (Nat.lt_succ_self _)).le,
      section_join _ (Nat.zero_le _) e,section_join _ (Nat.zero_le _) u.le,section_all]
  constructor
  · rw [section_last _ (Nat.zero_le _),read_pos p]
  · rw [section_head _ (by omega),read_pos q]
  · rw [section_last _ b.le,read_pos x]
  · rw [section_head _ (by omega),read_pos y]
  · rw [section_last _ d.le,read_pos z]
  rw [section_head _ u,read_pos t]

lemma rotated_gaps (L a d e k g h i) (r : Phase) :
    i ∈ gapsAt L (ports r a d e k g h) ↔
    i ∈ gapAt L a d ∨ i ∈ gapAt L e k ∨ i ∈ gapAt L g h := by
  cases r <;> simp only [ports,gapsAt,List.mem_append] <;> tauto
end CycleLengths.Shorten
