import CycleLengths.Guarded
namespace CycleLengths.Shorten
open Finset Mesh
open scoped Pointwise

structure Stock where
  row : List ℕ
  marks : Row
  used : Row
  allowed : LinksSet
  sums : Row

def initial (n : ℕ) (M : Row) : Stock := ⟨block 0 n,M,∅,∅,{0}⟩

structure Sound (n : ℕ) (T : Row) (f : ℕ → ℕ) (M : Row) (s : Stock) : Prop where
  arrows : s.allowed ⊆ arrowsE T f
  path : Reroute (basePath n s.allowed) s.row
  fixed : M ⊆ s.marks
  spare : Disjoint M s.used
  guard : Guard s.marks s.used
  intact : Intact (n+1) s.used s.row
  choices : Choices (basePath n (arrowsE T f)) s.used s.row s.sums
  current : #(dropped n s.row) ∈ s.sums

variable {n i j w : ℕ} {s t : Stock} {T M U H : Row} {f : ℕ → ℕ} {L K : List ℕ}

lemma pos_block (h : i ≤ n) : pos (block 0 n) i=i := by
  have a : i < (block 0 n).length := by rw [block_length];omega
  simpa [block_get,pos] using List.idxOf_getElem (block_nodup 0 n) i a

lemma initial_route (n : ℕ) (E) : Reroute (basePath n E) (block 0 n) :=
  (clean_block (Nat.zero_le n)).route (straight _ (Nat.zero_le n) le_rfl)

lemma initial_sound (n T f M) : Sound n T f M (initial n M) := by
  have eq : #(dropped n (block 0 n))=0 := by
    have z := (initial_route n ∅).size
    rw [block_length] at z;omega
  refine ⟨empty_subset _,initial_route n _,Subset.refl _,disjoint_empty_right _,guard_empty _,?_,?_,
    mem_singleton.mpr eq⟩
  · constructor
    · intro i hi _
      exact (block_mem (Nat.zero_le n)).mpr ⟨Nat.zero_le _,Nat.le_of_lt_succ hi⟩
    intro i hi _ _
    change apart (pos (block 0 n) i) (pos (block 0 n) (i+1))=1
    rw [pos_block (by omega),pos_block (by omega)];unfold apart;omega
  intro x hx
  exact ⟨_,initial_route n _,.same _,eq.trans (mem_singleton.mp hx).symm⟩

lemma Vary.keeps (p : Vary U L K) (h : i ∈ L) (ok : i ∉ U) : i ∈ K := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem h
  obtain ⟨C,D,rfl,_,_⟩ := p.split ok
  simp

lemma Sound.bound (u : Sound n T f M s) (h : i ∈ s.sums) : i ≤ width T f s.used ∧ i ≤ n := by
  obtain ⟨L,v,w,rfl⟩ := u.choices _ h
  have sub : dropped n L ⊆ s.used := by
    intro i hi
    obtain ⟨r,m⟩ := mem_sdiff.mp hi
    by_contra e
    exact m (List.mem_toFinset.mpr (w.keeps (u.intact.mem _ (mem_range.mp r) e) e))
  have := v.size
  have := v.strip.long
  exact ⟨(card_le_card sub).trans (Nat.le_add_right _ _),by omega⟩

lemma Sound.cap (u : Sound n T f M s) : #s.sums ≤ n+1 := by
  have h : s.sums ⊆ range (n+1) := fun _ e => mem_range.mpr (Nat.lt_succ_of_le (u.bound e).2)
  exact (card_le_card h).trans_eq (card_range _)

def Added (n : ℕ) (T : Row) (f : ℕ → ℕ) (w : ℕ) (s t : Stock) (H : Row) :=
  ∃ X Y Z r p q a d e k g h A B C D I J K L,
    Rooms (n+1) w T f s.marks s.used X Y Z ∧
    InPhase s.row X Y Z r ∧ inOrder s.row X a d ∧ inOrder s.row Y e k ∧ inOrder s.row Z g h ∧
    s.row=parts A I B J C K D ∧ Faces (ports r a d e k g h) A B C D ∧
    Exposed s.used (ports r a d e k g h) I J K ∧ Concealed t.used (ports r a d e k g h) I J K ∧
    t.used=s.used ∪ X ∪ Y ∪ Z ∧ s.marks ⊆ t.marks ∧ #t.marks ≤ #s.marks+6 ∧ Guard t.marks t.used ∧
    t.allowed ⊆ arrowsE T f ∧ s.allowed ⊆ t.allowed ∧ #t.allowed ≤ #s.allowed+4 ∧
    Fixed (basePath n t.allowed) p q a d e k g h ∧
    UsePass (basePath n t.allowed) p q e k g h (I++J++K) L ∧
    H=costsAt (basePath n (arrowsE T f)) p q e k g h (I++J++K) ∧
    t.row=twist r p q A B C D L ∧ t.sums=s.sums+H

lemma Added.numbers (v : Added n T f w s t H) :
    #t.marks ≤ #s.marks+6 ∧ #t.allowed ≤ #s.allowed+4 ∧
    width T f t.used ≤ width T f s.used + 3*w ∧ t.sums=s.sums+H := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,_,_,_,_,_,_,_,_,e,_,a,_,_,_,b,_,_,_,_,k⟩ := v
  exact ⟨a,b,e.symm ▸ r.width_bound,k⟩

lemma Fixed.enlarge {E F : LinksSet} {p q : Bool} {a d e k g h : ℕ}
    (v : Fixed (basePath n E) p q a d e k g h) (sub : E ⊆ F) :
    Fixed (basePath n F) p q a d e k g h := by
  obtain ⟨_,m,_,t⟩ := v.extract
  exact t F (Subset.trans m sub)

theorem Added.sound (v : Added n T f w s t H) (u : Sound n T f M s) : Sound n T f M t := by
  obtain ⟨X,Y,Z,r,p,q,a,d,e,k,g,h,A,B,C,D,I,J,K,L,b,_,_,_,_,row,port,op,cov,used,
    sub,_,guard,arr,inc,_,fixed,pass,rfl,res,sums⟩ := v
  have keep : s.used ⊆ t.used := by rw [used];intro i hi;simp [hi]
  have path := u.path.enlarge inc
  have ok := u.intact
  have alt := u.choices
  have current := u.current
  rw [row] at path ok alt current
  have base := install path port fixed pass
  have large := pass.enlarge arr
  refine ⟨arr,res.symm ▸ base,Subset.trans u.fixed sub,used.symm ▸ b.free u.fixed u.spare,guard,
    ?_,?_,?_⟩
  · rw [res]
    exact ok.retain keep port cov path.simple base.simple
  · rw [res,sums]
    exact alt.extend port op keep cov.middle (fixed.enlarge arr) large (fun _ l => costsAt_iff.mp l)
  rw [res,sums]
  have z := (pass.1.subperm pass.2.1).length_le
  let y := (I++J++K).length-L.length
  have yz : y+L.length=(I++J++K).length := Nat.sub_add_cancel z
  rw [twist_size path base yz]
  exact mem_add.mpr ⟨_,current,_,costsAt_iff.mpr ⟨_,large,yz⟩,rfl⟩
end CycleLengths.Shorten
