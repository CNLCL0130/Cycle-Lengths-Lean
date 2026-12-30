import CycleLengths.Surviving
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} {a b d : ℕ} {C : Tracks G a b}

noncomputable def allLinks (C : Tracks G a b) : Finset Link := by
  classical
  exact ((range (a+1)) ×ˢ (range (b+1))).filter (fun p => C.Valid p.1 p.2)

lemma all_links (C : Tracks G a b) : C.Edges C.allLinks := by
  classical
  exact fun _ h => (mem_filter.mp h).2

lemma link_mem {x y : ℕ} (h : C.Valid x y) : (x,y) ∈ C.allLinks := by
  classical
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.1),
    mem_range.mpr (Nat.lt_succ_of_le h.2.1)⟩,h⟩

lemma head_cover (C : Tracks G a b) :
    #(C.P.vertices ∪ C.P.heads C.Q) ≤ a+1 := by
  classical
  have sub : C.P.vertices ∪ C.P.heads C.Q ⊆ range (a+1) := by
    intro x hx
    rcases mem_union.mp hx with g|g
    · exact mem_range.mpr (Nat.lt_succ_of_le (C.P.vertex_iff.mp g).1)
    exact (mem_filter.mp g).1
  simpa using card_le_card sub

lemma covered_links (C : Tracks G a b) :
    C.covered ≤ #C.P.vertices + #C.Q.vertices + 2*#C.allLinks := by
  classical
  have p : C.P.heads C.Q ⊆ C.allLinks.image Prod.fst := by
    intro x hx
    obtain ⟨u,y,v,e⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨(x,y),link_mem ⟨Nat.le_of_lt_succ (mem_range.mp u),v,e⟩,rfl⟩
  have q : C.Q.heads C.P ⊆ C.allLinks.image Prod.snd := by
    intro y hy
    obtain ⟨u,x,v,e⟩ := mem_filter.mp hy
    exact mem_image.mpr ⟨(x,y),link_mem ⟨v,Nat.le_of_lt_succ (mem_range.mp u),e.symm⟩,rfl⟩
  have := (card_le_card p).trans card_image_le
  have := (card_le_card q).trans card_image_le
  have := card_union_le C.P.vertices (C.P.heads C.Q)
  have := card_union_le C.Q.vertices (C.Q.heads C.P)
  unfold covered
  omega

lemma aggregate {n r m q : ℕ} (p : 0<d) (two : 2 ≤ r) (size : d*m ≤ n)
    (u : q ≤ 2*(r*((n-d*m)/d+1))+r*m) :
    4*m+2*q ≤ 4*r*(n/d+1) := by
  have t := Nat.mul_le_mul_right m two
  have eq : (n-d*m)/d+m = n/d := by
    have w := Nat.add_mul_div_left (n-d*m) m p
    rw [Nat.sub_add_cancel size] at w
    exact w.symm
  rw [← eq,show (n-d*m)/d+m+1 = (n-d*m)/d+1+m by omega,Nat.mul_assoc 4,
    Nat.mul_add r]
  omega

theorem many_classes (div : C.Divisible d) (big : 2<d)
    (r : 2 ≤ #(residues d (C.P.joined C.Q))) :
    C.covered ≤ 4*#(residues d (C.P.joined C.Q))*((a+b+1)/d+1) := by
  obtain ⟨E⟩ := C.P.erasure big div.modulus
  obtain ⟨H⟩ := C.Q.erasure big div.swap.modulus
  have b1 : #C.P.vertices ≤ 4*E.loss := E.bound
  have b2 : #C.Q.vertices ≤ 4*H.loss := H.bound
  have lim : d*(E.loss+H.loss) ≤ a+b+1 := by
    have := E.last
    have := H.last
    rw [Nat.mul_add]
    omega
  have c := C.covered_links
  have e := aggregate (by omega : 0<d) r lim (count_links E H C.all_links div big r)
  omega

theorem lemma3_5_second (dp : 0 < d) (div : C.Divisible d)
    (link : ∃ x y, C.Valid x y) :
    C.covered ≤ 4*#(residues d (C.P.joined C.Q))*((a+b+1)/d+1) := by
  obtain ⟨x,y,e⟩ := link
  let r := #(residues d (C.P.joined C.Q))
  have nz : 0 < r := card_pos.mpr ⟨_,mem_image_of_mem _ (direct e)⟩
  by_cases small : d ≤ 4*r
  · have upper : C.covered ≤ a+b+2 := by
      have l := C.head_cover
      have t := C.swap.head_cover
      change #(C.Q.vertices ∪ C.Q.heads C.P) ≤ b+1 at t
      unfold covered
      omega
    exact upper.trans ((Nat.lt_mul_div_succ (a+b+1) dp).trans_le
      (Nat.mul_le_mul_right _ small))
  have big : 2<d := by omega
  by_cases one : r=1
  · change C.covered ≤ 4*r*_
    rw [one,Nat.mul_one]
    exact one_class big div one
  exact many_classes div big (by change 2 ≤ r;omega)

theorem lemma3_5 :
    ∃ c : ℕ, ∀ {V : Type u} {G : SimpleGraph V} {a b : ℕ} (C : Tracks G a b),
      (∃ x y, C.Valid x y) →
      C.covered ≤ 4*#(C.P.joined C.Q) + c*(#C.costs-1) ∧
      ∀ d : ℕ, 0 < d → (∀ j ∈ C.costs, d ∣ j) →
      C.covered ≤ 4*#(residues d (C.P.joined C.Q))*((a+b+1)/d+1) :=
  ⟨448*cost,fun C h => ⟨C.lemma3_5_first,fun _ dp div => lemma3_5_second dp div h⟩⟩
end CycleLengths.Links.Tracks
