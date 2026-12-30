import CycleLengths.FromLinks
import CycleLengths.Sharp
open Finset SimpleGraph
namespace CycleLengths
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

noncomputable def through [Fintype V] (G : SimpleGraph V) (x y : V) : Finset ℕ := by
  classical
  exact (spectrum G).filter fun k => ∃ z, ∃ p : G.Walk z z,
    p.IsCycle ∧ p.length=k ∧ s(x,y) ∈ p.edges

lemma close_edge [Fintype V] {a b : V} {p : G.Walk a b} (h : p.IsPath)
    (e : G.Adj a b) (len : 2 ≤ p.length) : p.length+1 ∈ through G a b := by
  classical
  have hx : (p.cons e.symm).IsCycle := by
    refine (Walk.cons_isCycle_iff _ _).mpr ⟨h,?_⟩
    cases p with
    | nil => simp at len
    | @cons x y z f q =>
      rw [Walk.edges_cons,List.mem_cons]
      intro t
      obtain ⟨hq,hx⟩ := (Walk.cons_isPath_iff _ _).mp h
      rcases t with eq|mem
      · rcases Sym2.eq_iff.mp eq with ⟨bad,_⟩|⟨rfl,_⟩
        · exact e.ne bad.symm
        rw [Walk.isPath_iff_eq_nil] at hq
        subst q
        simp at len
      exact hx (q.snd_mem_support_of_mem_edges mem)
  unfold through
  exact mem_filter.mpr ⟨mem_spectrum.mpr (close h e len),b,p.cons e.symm,hx,rfl,
    by rw [Walk.edges_cons,List.mem_cons]; exact .inl (Sym2.eq_swap)⟩

lemma through_symm [Fintype V] (x y : V) : through G x y = through G y x := by
  classical
  unfold through
  rw [Sym2.eq_swap (a := x) (b := y)]

namespace Segment
lemma head_mem {m k : ℕ} {P : Segment G n} {Q : Segment G m} (a : k ≤ n)
    (b : ∃ j ≤ m, G.Adj (P.v k) (Q.v j)) : k ∈ P.heads Q := by
  classical
  unfold heads
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),b⟩

variable [Fintype V]
lemma saving_lengths (P : Segment G n) (e : G.Adj (P.v 0) (P.v n)) :
    #P.savings ≤ #(through G (P.v 0) (P.v n))+2 := by
  classical
  let T := through G (P.v 0) (P.v n)
  have s : P.savings ⊆ (T.image (fun k => n+1-k)) ∪ {n,n-1} := by
    intro t ht
    unfold savings at ht
    obtain ⟨_,k,hk,p,g,l,_⟩ := mem_filter.mp ht
    by_cases b : 2 ≤ p.length
    · exact mem_union_left _ (mem_image.mpr ⟨p.length+1,close_edge g e b,by omega⟩)
    exact mem_union_right _ (by rw [mem_insert,mem_singleton];omega)
  have t := (card_le_card s).trans (card_union_le _ _)
  exact t.trans (Nat.add_le_add card_image_le card_le_two)

lemma joined_lengths {m : ℕ} (P : Segment G n) (Q : Segment G m)
    (e : G.Adj (P.v 0) (Q.v 0)) :
    #(P.joined Q) ≤ #(through G (P.v 0) (Q.v 0))+2 := by
  classical
  let T := through G (P.v 0) (Q.v 0)
  have s : P.joined Q ⊆ (T.image (fun k => k-1)) ∪ {0,1} := by
    intro t ht
    unfold joined at ht
    obtain ⟨_,p,h,l,_⟩ := mem_filter.mp ht
    by_cases b : 2 ≤ p.length
    · exact mem_union_left _ (mem_image.mpr ⟨p.length+1,close_edge h e b,by omega⟩)
    exact mem_union_right _ (by rw [mem_insert,mem_singleton];omega)
  have t := (card_le_card s).trans (card_union_le _ _)
  exact t.trans (Nat.add_le_add card_image_le card_le_two)
end Segment

namespace RingOrder
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (C : RingOrder G n)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma onto (order : Fintype.card V = n) {p : ℕ} (hp : p<n) (x : V) :
    ∃ j < n, C.atP p j=x := by
  let f := fun i : Fin n => C.atP p i.val
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j h => Fin.ext (C.distinct hp i.isLt j.isLt h),by rw [Fintype.card_fin,order]⟩
  obtain ⟨j,hj⟩ := bij.2 x
  exact ⟨j.val,j.isLt,hj⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma long_side (order : Fintype.card V = n) {x y : V} (e : G.Adj x y) :
    ∃ p < n, ∃ j < n, n ≤ 2*j ∧
      ((C.atP p 0=x ∧ C.atP p j=y) ∨ (C.atP p 0=y ∧ C.atP p j=x)) := by
  have pos := C.pos
  obtain ⟨p,hp,xp⟩ := C.onto order (by omega : 0<n) x
  have eq : C.atP p 0 = x := by simpa [atP,rot] using xp
  obtain ⟨j,hj,yp⟩ := C.onto order hp y
  have ne : j ≠ 0 := fun h => e.ne (by rw [← eq,← yp,h])
  by_cases big : n ≤ 2*j
  · exact ⟨p,hp,j,hj,big,.inl ⟨eq,yp⟩⟩
  refine ⟨rot n p j,Nat.mod_lt _ (by omega),n-j,by omega,by omega,.inr ⟨?_,?_⟩⟩
  · simpa [atP,rot] using yp
  rw [← eq,atP,atP,rot,rot,rot,Nat.mod_add_mod,show p+j+(n-j) = p+n by omega,
      Nat.add_mod_right,Nat.add_zero]

def pieceAt {p i m : ℕ} (hp : p<n) (b : i+m<n) : Segment G m where
  v := fun j => C.atP p (i+j)
  inj := by
    intro j k hj hk e
    exact Nat.add_left_cancel (C.distinct hp (i:=i+j) (j:=i+k) (by omega) (by omega) e)
  edge := fun j _ => C.along p (i+j)

lemma cover_middle (order : Fintype.card V = n) (deg : 3 ≤ G.minDegree)
    {p j : ℕ} (hp : p<n) (hj : j<n) (_bj : n≤2*j)
    (P : Segment G j) (A : Segment G (j-1)) (B : Segment G (n-1-j))
    (pe : ∀ i, P.v i=C.atP p i) (ae : ∀ i, A.v i=C.atP p i) (be : ∀ i, B.v i=C.atP p (j+i)) :
    j-1 ≤ #P.vertices + #(A.heads B) := by
  classical
  have sub : Ioo 0 j ⊆ P.vertices ∪ A.heads B := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Ioo.mp hi
    have h : ¬ G.neighborFinset (P.v i) ⊆ {P.v (i-1),P.v (i+1)} := by
      intro sub
      have f := (card_le_card sub).trans card_le_two
      rw [card_neighborFinset_eq_degree] at f
      have := G.minDegree_le_degree (P.v i)
      omega
    obtain ⟨z,hz,hn⟩ := not_subset.mp h
    obtain ⟨t,ht,rfl⟩ := C.onto order hp z
    have g := (G.mem_neighborFinset _ _).mp hz
    by_cases le : t≤j
    · rw [← pe t] at hn g
      have ne := g.ne
      have a : t≠i-1 := fun h' => hn (by rw [h'];simp)
      have b : t≠i+1 := fun h' => hn (by rw [h'];simp)
      have c : t≠i := fun h' => ne (by rw [h'])
      exact mem_union_left _ (P.vertex_iff.mpr ⟨by omega,t,le,by omega,g⟩)
    apply mem_union_right
    refine Segment.head_mem (by omega) ⟨t-j,by omega,?_⟩
    rwa [ae,be,Nat.add_sub_of_le (by omega : j≤t),← pe]
  have := (card_le_card sub).trans (card_union_le _ _)
  simpa using this

theorem bound (order : Fintype.card V = n) (deg : 3 ≤ G.minDegree)
    {L D : ℕ} (links : Segment.LinkBound.{u} L)
    (chords : ∀ {V : Type u} {G : SimpleGraph V} {n : ℕ} (P : Segment G n),
      Segment.covered P.chords ≤ D*(#P.savings-1))
    {p j : ℕ} (hp : p<n) (hj : j<n) (bj : n≤2*j)
    (e : G.Adj (C.atP p 0) (C.atP p j)) :
    n ≤ (6*(D+L)+2) * #(through G (C.atP p 0) (C.atP p j)) := by
  classical
  have pos := C.pos
  let P := C.pieceAt hp (by omega : 0+j<n)
  let A := C.pieceAt hp (by omega : 0+(j-1)<n)
  let B := C.pieceAt hp (by omega : j+(n-1-j)<n)
  let T := through G (C.atP p 0) (C.atP p j)
  have pe (i) : P.v i = C.atP p i := by simp [P,pieceAt]
  have ae (i) : A.v i = C.atP p i := by simp [A,pieceAt]
  have be (i) : B.v i = C.atP p (j+i) := rfl
  have cn := C.cover_middle order deg hp hj bj P A B pe ae be
  have ep : G.Adj (P.v 0) (P.v j) := by rwa [pe,pe]
  have es : G.Adj (A.v 0) (B.v 0) := by rwa [ae,be, Nat.add_zero]
  have le := Segment.saving_lengths P ep
  have li := Segment.joined_lengths A B es
  rw [pe,pe] at le
  rw [ae,be,Nat.add_zero] at li
  have cp : #P.vertices ≤ D*(#T+2) :=
    (chords P).trans (Nat.mul_le_mul_left D ((Nat.sub_le _ _).trans le))
  have al := links A B (by
    intro i h k g eq
    rw [ae,be] at eq
    have := C.distinct hp (i:=i) (j:=j+k) (by omega) (by omega) eq
    omega)
  have ab : #(A.heads B) ≤ L*(#T+2) := al.trans (Nat.mul_le_mul_left _ li)
  have one : 0 < #T := by
    have q : Route G P.v 0 j j := by simpa using (Route.straight (G:=G) (v:=P.v)
      (Nat.zero_le j) (fun i _ hi => P.edge _ hi))
    obtain ⟨w,g,h,_⟩ := q.toPath (fun i k _ r _ t => P.inj i k r t)
    have a := close_edge g ep (by omega)
    rw [h,pe,pe] at a
    exact card_pos.mpr ⟨_,a⟩
  change n ≤ (6*(D+L)+2)*#T
  have ck : j-1 ≤ (D+L)*(#T+2) := by rw [Nat.add_mul];exact cn.trans (Nat.add_le_add cp ab)
  have m := Nat.mul_le_mul_left (D+L) (by omega : #T+2 ≤ 3*#T)
  rw [← Nat.mul_assoc, Nat.mul_comm _ 3, Nat.mul_assoc] at m
  rw [Nat.add_mul, Nat.mul_assoc]
  omega
end RingOrder
def Prescribed : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsHamiltonian → 3 ≤ G.minDegree →
    ∀ x y, G.Adj x y → Fintype.card V ≤ D * #(through G x y)

theorem prescribed_of_links (links : Segment.Lemma2_1.{u}) : Prescribed.{u} := by
  obtain ⟨D,_,chords⟩ := Segment.lemma2_2_of_lemma2_1 links
  obtain ⟨L,_,h⟩ := links
  refine ⟨6*(D+L)+2,by omega,?_⟩
  intro V _ _ G _ ham deg x y e
  have b := card_le_univ (G.neighborFinset x)
  rw [card_neighborFinset_eq_degree] at b
  have := G.minDegree_le_degree x
  obtain ⟨C⟩ := hamilton_order ham (by omega)
  obtain ⟨p,hp,j,hj,bj,s⟩ := C.long_side rfl e
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact C.bound rfl deg h (D:=D) (@chords) hp hj bj e
  rw [through_symm]
  exact C.bound rfl deg h (D:=D) (@chords) hp hj bj e.symm

theorem theorem1_of_links (links : Segment.Lemma2_1.{u}) : Theorem1.{u} := by
  obtain ⟨D,d,h⟩ := prescribed_of_links links
  refine ⟨D,d,?_⟩
  intro V _ _ G _ ham deg
  classical
  by_cases zero : Fintype.card V=0
  · omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have size := G.minDegree_le_degree x
  rw [← card_neighborFinset_eq_degree] at size
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < #(G.neighborFinset x))
  have sub : through G x y ⊆ spectrum G := by unfold through;exact filter_subset _ _
  exact (h V G ham deg x y ((G.mem_neighborFinset x y).mp hy)).trans
    (Nat.mul_le_mul_left D (card_le_card sub))
end CycleLengths
