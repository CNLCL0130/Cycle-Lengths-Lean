import CycleLengths.Transit
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
open scoped Pointwise
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {C : Tracks G a b}
    {S T : Row} {f : ℕ → ℕ} {w z : ℕ} {p q : Bool}

def Score (C : Tracks G a b) (S : Row) (f : ℕ → ℕ) (p q : Bool) (n : ℕ) :=
  ∃ r s : Bool, ∃ A : Finset ℤ, n+1 ≤ #A ∧ ∀ x ∈ A,
    ∃ i j : ℤ, C.Transit S f p r i ∧ C.Transit S f q s j ∧ i-j=x

def Flex (C : Tracks G a b) (S : Row) (f : ℕ → ℕ) (n : ℕ) :=
  ∃ p q : Bool, C.Score S f p q n

def Ready (C : Tracks G a b) (S : Row) (f : ℕ → ℕ) (n : ℕ) :=
  ∀ p q : Bool, C.Score S f p q n

lemma ready_zero : C.Ready S f 0 := by
  intro p q
  refine ⟨p,q,{0},by simp,?_⟩
  intro x hx
  exact ⟨0,0,straight_transit _,straight_transit _,by rw [mem_singleton.mp hx];simp⟩

lemma flex_zero : C.Flex S f 0 := ⟨true,true,ready_zero _ _⟩

lemma Flex.mono (h : C.Flex S f w) (sub : S ⊆ T) : C.Flex T f w := by
  obtain ⟨p,q,r,s,A,c,g⟩ := h
  refine ⟨p,q,r,s,A,c,?_⟩
  intro x hx
  obtain ⟨i,j,u,v,e⟩ := g _ hx
  exact ⟨i,j,u.mono sub,v.mono sub,e⟩

lemma Flex.add (h : C.Flex S f w) (g : C.Ready T f z)
    (ns : S.Nonempty) (nt : T.Nonempty) (d : Before f S T) :
    C.Flex (S ∪ T) f (w+z) := by
  obtain ⟨p,q,r,s,A,c,l⟩ := h
  obtain ⟨u,v,B,t,m⟩ := g r s
  have := sum_lower (card_pos.mp (by omega : 0 < #A)) (card_pos.mp (by omega : 0 < #B))
  refine ⟨p,q,u,v,A+B,by omega,?_⟩
  intro x hx
  obtain ⟨y,hy,k,hk,rfl⟩ := mem_add.mp hx
  obtain ⟨i,j,li,lj,e⟩ := l _ hy
  obtain ⟨a,b,ma,mb,g⟩ := m _ hk
  exact ⟨i+a,j+b,li.add ma ns nt d,lj.add mb ns nt d,by omega⟩

lemma Flex.prepend (h : C.Flex T f w) (fit : C.Fits S f)
    (ns : S.Nonempty) (nt : T.Nonempty) (d : Before f S T) :
    C.Ready (S ∪ T) f w := by
  obtain ⟨p,q,r,s,A,c,l⟩ := h
  intro u v
  obtain ⟨i,g⟩ := switch fit ns u p
  obtain ⟨j,k⟩ := switch fit ns v q
  refine ⟨r,s,A+{i-j},by rwa [card_add_singleton],?_⟩
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
  obtain ⟨m,n,z,t,e⟩ := l a ha
  rw [mem_singleton.mp hb]
  exact ⟨i+m,j+n,g.add z ns nt d,k.add t ns nt d,by omega⟩

lemma flex_two {k : ℤ} (h : C.Transit S f p p k) (nz : k ≠ 0) : C.Flex S f 1 := by
  refine ⟨p,p,p,p,{k,0},by rw [card_pair nz],?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨_,0,h,straight_transit _,by simp⟩
  exact ⟨0,0,straight_transit _,straight_transit _,by rw [mem_singleton.mp hx];simp⟩

lemma flex_switch (h : C.Fits S f) (g : C.Fits T f)
    (ns : S.Nonempty) (nt : T.Nonempty) (d : Before f S T) :
    C.Flex (S ∪ T) f 1 := by
  obtain ⟨x,hx⟩ := ns
  obtain ⟨y,hy⟩ := nt
  have a := (jump h hx).1.add (jump g hy).2 ⟨x,hx⟩ ⟨y,hy⟩ d
  have b := (jump h hx).2.add (jump g hy).1 ⟨x,hx⟩ ⟨y,hy⟩ d
  by_cases e : (x:ℤ)-f x+1+((f y:ℤ)-y+1)=0
  · exact flex_two b (by omega)
  exact flex_two a e

lemma flex_image (U : Row) (r s : Bool) (l : Row) (a b : ℕ → ℤ)
    (g : ∀ x ∈ l, C.Transit U f p r (a x) ∧ C.Transit U f q s (b x))
    (inj : ∀ x y, a x - b x = a y - b y → x=y) :
    ∃ n, C.Flex U f n ∧ #l ≤ n+1 := by
  rcases l.eq_empty_or_nonempty with eq|pos
  · exact ⟨0,flex_zero,by simp [eq]⟩
  let A := l.image (fun x => a x - b x)
  have c : #A = #l := card_image_of_injOn (fun x _ y _ => inj x y)
  have := card_pos.mpr pos
  refine ⟨#l-1,⟨p,q,r,s,A,by omega,?_⟩,by omega⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨_,_,(g _ hx).1,(g _ hx).2,rfl⟩

lemma flex_block (h : C.Fits S f) (bl : Block f S) :
    ∃ w, C.Flex S f w ∧ #S ≤ 2*w+4 := by
  obtain ⟨x,hx,y,hy,c,range⟩ := bl
  let U := S.filter fun i => x < i ∧ f i ≤ f x
  let W := S.filter fun i => i < y ∧ f y ≤ f i
  have sub : S ⊆ U ∪ W ∪ {x,y} := by
    intro i hi
    have := range _ hi
    simp only [U,W,mem_filter,mem_union,mem_insert,mem_singleton,hi,true_and]
    omega
  obtain ⟨m,mf,mc⟩ := flex_image (C:=C) (p:=true) (q:=true) (f:=f) S true false U
    (fun i : ℕ => (x:ℤ)-i+f x-f i+2) (fun i : ℕ => (i:ℤ)-f i+1) (by
      intro i hi
      obtain ⟨u,v,d⟩ := mem_filter.mp hi
      exact ⟨detour h hx u v d,(jump h u).1⟩) (by intro i j e;dsimp at e;omega)
  obtain ⟨n,nf,nc⟩ := flex_image (C:=C) (p:=true) (q:=false) (f:=f) S true true W
    (fun i : ℕ => (i:ℤ)-y+f i-f y+2) (fun i : ℕ => (f i:ℤ)-i+1) (by
      intro i hi
      obtain ⟨u,v,d⟩ := mem_filter.mp hi
      exact ⟨detour h u hy v d,(jump h u).2⟩) (by intro i j e;dsimp at e;omega)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le U W
  have : #({x,y} : Row) ≤ 2 := card_le_two
  rcases le_total m n with l|l
  · exact ⟨n,nf,by omega⟩
  exact ⟨m,mf,by omega⟩

lemma flex_pair (h : C.Fits S f) (g : C.Fits T f)
    (l : Block f S) (r : Block f T) (d : Before f S T) :
    ∃ w, C.Flex (S ∪ T) f w ∧ #S+#T ≤ 12*w := by
  obtain ⟨i,hi,si⟩ := flex_block h l
  obtain ⟨j,hj,tj⟩ := flex_block g r
  rcases le_total i j with e|e
  · by_cases p : j = 0
    · exact ⟨1,flex_switch h g l.pos r.pos d,by omega⟩
    exact ⟨j,hj.mono subset_union_right,by omega⟩
  by_cases p : i = 0
  · exact ⟨1,flex_switch h g l.pos r.pos d,by omega⟩
  exact ⟨i,hi.mono subset_union_left,by omega⟩
end CycleLengths.Links.Tracks
