import CycleLengths.LinkMod
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
open scoped Pointwise
universe u
variable {V : Type u} {G : SimpleGraph V} {a b d i j : ℕ} {C : Tracks G a b}

abbrev Link := ℕ × ℕ
def label (d : ℕ) (p : Link) := code d p.1 p.2
def Ordered (d : ℕ) (F : Finset Link) :=
  ∀ p ∈ F, ∀ q ∈ F, p.2 < q.2 → label d p - label d q = 2
def Edges (C : Tracks G a b) (F : Finset Link) := ∀ p ∈ F, C.Valid p.1 p.2

variable {F : Finset Link}
lemma Ordered.identify (o : Ordered d F) (big : 2 < d)
    {p q : Link} (hp : p ∈ F) (hq : q ∈ F) (eq : label d p = label d q) :
    p.2=q.2 ∧ (p.1:ZMod d) = q.1 := by
  have nz : (2 : ZMod d) ≠ 0 := by
    intro h
    have dvd : d ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using h)
    exact not_le_of_gt big (Nat.le_of_dvd (by decide) dvd)
  have same : p.2=q.2 := by
    rcases lt_trichotomy p.2 q.2 with l|l|l
    · have e := o _ hp _ hq l
      rw [eq,sub_self] at e
      exact False.elim (nz e.symm)
    · exact l
    have e := o _ hq _ hp l
    rw [eq,sub_self] at e
    exact False.elim (nz e.symm)
  unfold label code at eq
  rw [same] at eq
  exact ⟨same,sub_left_inj.mp eq⟩

lemma Ordered.few (o : Ordered d F) :
    #(F.image (label d)) ≤ 2 ∨ ∃ y, ∀ p ∈ F, p.2=y := by
  rcases F.eq_empty_or_nonempty with eq|h
  · left;simp [eq]
  obtain ⟨p,hp,l⟩ := exists_min_image F Prod.snd h
  by_cases c : ∀ q ∈ F, q.2 = p.2
  · exact .inr ⟨_,c⟩
  push_neg at c
  obtain ⟨q,hq,e⟩ := c
  have lt := lt_of_le_of_ne (l _ hq) (Ne.symm e)
  have m := o _ hp _ hq lt
  have sub : F.image (label d) ⊆ {label d p,label d q} := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rcases (l z hz).eq_or_lt with a|a
    · exact mem_insert.mpr (.inl (sub_left_inj.mp ((o z hz q hq (by omega)).trans m.symm)))
    exact mem_insert.mpr (.inr (mem_singleton.mpr
      (sub_right_inj.mp ((o p hp z hz a).trans m.symm))))
  exact .inl ((card_le_card sub).trans card_le_two)

lemma Ordered.two (o : Ordered d F) (big : 2 < d)
    (inj : ∀ p ∈ F, ∀ q ∈ F, p.2=q.2 → p=q) : #F ≤ 2 := by
  rcases o.few with l|⟨y,e⟩
  · have u : (F:Set Link).InjOn (label d) :=
      fun _ hp _ hq eq => inj _ hp _ hq (o.identify big hp hq eq).1
    rwa [card_image_of_injOn u] at l
  have g : #F ≤ 1 := card_le_one.mpr (fun _ hp _ hq => inj _ hp _ hq ((e _ hp).trans (e _ hq).symm))
  omega

lemma labels_bound (o : Ordered d F) (g : C.Edges F)
    (r : 2 ≤ #(residues d (C.P.joined C.Q))) :
    #(F.image (label d)) ≤ #(residues d (C.P.joined C.Q)) := by
  rcases o.few with l|⟨y,e⟩
  · exact l.trans r
  let z := -((y:ZMod d)+y+1)
  have sub : F.image (label d) ⊆ residues d (C.P.joined C.Q)+{z} := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have hm : ((p.1+p.2+1:ℕ):ZMod d) ∈ residues d (C.P.joined C.Q) :=
      mem_image_of_mem _ (direct (g _ hp))
    refine mem_add.mpr ⟨_,hm,z,mem_singleton_self _,?_⟩
    simp only [label,code,z,e _ hp,Nat.cast_add,Nat.cast_one]
    ring
  have := card_le_card sub
  rwa [card_add_singleton] at this

lemma coord_inj {x y : ℕ} (hx : i<x) (hy : i<y) (eq : (x:ZMod d)=y)
    (t : (x-i-1)/d = (y-i-1)/d) : x=y := by
  have m : x-i-1 ≡ y-i-1 [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_sub (by omega : 1 ≤ x-i),Nat.cast_sub (by omega : i ≤ x),
      Nat.cast_sub (by omega : 1 ≤ y-i),Nat.cast_sub (by omega : i ≤ y),eq]
  have l := Nat.mod_add_div (x-i-1) d
  rw [show (x-i-1)%d=(y-i-1)%d from m,t,Nat.mod_add_div] at l
  omega

theorem lost_links (h : C.Edges F) (ch : C.P.chord i j)
    (inside : ∀ p ∈ F, i<p.1 ∧ p.1<j)
    (div : C.Divisible d) (big : 2<d) (r : 2 ≤ #(residues d (C.P.joined C.Q))) :
    #F ≤ #(residues d (C.P.joined C.Q))*((j-i-1)/d) := by
  have o : Ordered d F := fun p hp q hq lt => link_mod div (h _ hp) (h _ hq) ch
    (inside p hp).1 (inside p hp).2 (inside q hq).1 (inside q hq).2 lt
  let m := (j-i-1)/d
  have dvd : d ∣ j-i-1 := div _ (cost_first (Segment.single ch))
  have e : m*d = j-i-1 := Nat.div_mul_cancel dvd
  have le : #F ≤ #((F.image (label d)) ×ˢ range m) := by
    apply card_le_card_of_injOn (fun p => (label d p,(p.1-i-1)/d))
    · intro p hp
      have := inside p hp
      exact mem_product.mpr ⟨mem_image_of_mem _ hp,mem_range.mpr
        ((Nat.div_lt_iff_lt_mul (by omega : 0<d)).mpr (by omega))⟩
    intro p hp q hq eq
    obtain ⟨l,t⟩ := Prod.mk.inj eq
    obtain ⟨y,x⟩ := o.identify big hp hq l
    exact Prod.ext (coord_inj (inside _ hp).1 (inside _ hq).1 x t) y
  rw [card_product,card_range] at le
  exact le.trans (Nat.mul_le_mul_right _ (labels_bound o h r))
end CycleLengths.Links.Tracks
