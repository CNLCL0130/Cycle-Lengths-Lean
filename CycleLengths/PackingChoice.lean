import CycleLengths.BoxOrders
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι : Type*} {S A : Finset ι} {X Y : ι → ℕ} {C D : Row}
  {n d u r : ℕ} {i : ι}

structure Ladder where
  outer : Row
  fine : Row
  k : ℕ
  scale : ℕ → ℕ
  tile : ℕ → Row
  pre : ℕ → Row
  final : ℕ → Row
  w : ℕ → ℕ
  t : ℕ → ℕ

namespace Ladder
variable {L : Ladder}

structure Fits (L : Ladder) (n d : ℕ) : Prop where
  steps : 0<L.k
  length : 8*d ≤ L.k
  shrink : ∀ a < L.k, L.scale (a+1) ≤ L.scale a
  fineSmall : Narrow n L.fine (L.scale L.k)
  first : ∀ a < L.k, Finer n L.outer (L.tile a)
  second : ∀ a < L.k, Finer n (L.tile a) (L.pre a)
  third : ∀ a < L.k, Finer n (L.pre a) L.fine
  tiles : ∀ a < L.k, Narrow n (L.tile a) (L.w a)
  prep : ∀ a < L.k, Narrow n (L.pre a) (L.t a)
  close : ∀ a < L.k, L.w a+L.scale (a+1) ≤ L.scale a+1

def loss (L : Ladder) (a r : ℕ) := cellCost (L.tile a) (L.t a)+
    cutLoss (L.tile a) (L.pre a) (L.final a) (L.scale (a+1)) r

def size (L : Ladder) (a : ℕ) := boxLimit (L.tile a) (L.pre a)

def Hit (L : Ladder) (S : Finset ι) (X Y : ι → ℕ) (i : ι) :=
  Ready (cluster S (targets X Y (level L.outer)) i)
    (fun j => level L.fine (X j)) (fun j => level L.fine (Y j)) i ∨
    ∃ a < L.k, ∃ e j, Pivot S X Y (L.tile a) (L.pre a) (i,e) j ∧
      endCell X Y (L.tile a) (i,e) ≠ endCell X Y (L.tile a) j

noncomputable def available (L : Ladder) (S : Finset ι) (X Y : ι → ℕ) := by
  classical
  exact S.filter (L.Hit S X Y)

def Arranged (L : Ladder) (A : Finset ι) (X Y : ι → ℕ) (a r : ℕ) :=
  Sorted A X Y (boxNames X Y (L.tile a) (L.pre a)) (L.final a) (L.size a) r

lemma Hit.mono (p : L.Hit A X Y i) (s : A ⊆ S) : L.Hit S X Y i := by
  rcases p with ⟨t,j,h⟩|⟨a,ha,e,j,h,q⟩
  · let V := fun i => level L.fine (Y i)
    let g := targets X Y (level L.outer)
    have sub : cluster A g i ⊆ cluster S g i := fun _ m =>
      mem_filter.mpr ⟨s (mem_filter.mp m).1,(mem_filter.mp m).2⟩
    have v (p) (hp : sides (cluster A g i) V t p) : sides (cluster S g i) V t p :=
      ⟨sub hp.1,sub hp.2.1,hp.2.2⟩
    exact .inl ⟨t,j,h.imp (fun w => w.weaken v) (fun w => w.weaken v)⟩
  exact .inr ⟨a,ha,e,j,h.grow s,q⟩

theorem Fits.arrange [DecidableEq ι] (h : Fits L n d) (dp : 0<d) (m : Matching S X Y n)
    (long : ∀ i ∈ S, level L.outer (X i)<level L.outer (Y i))
    (no : ∀ i ∈ S, ¬L.Hit S X Y i) (r : ℕ) :
    ∃ a < L.k, ∃ A ⊆ S, #(S \ A) ≤ #S/d+L.loss a r ∧ L.Arranged A X Y a r := by
  let C := targets X Y (level L.outer)
  let U := fun i => level L.fine (X i)
  let V := fun i => level L.fine (Y i)
  have x : resolves S X U (L.scale L.k) :=
    fun _ hi _ hj => h.fineSmall.resolve (m.fit _ hi).1 (m.fit _ hj).1
  have y : resolves S Y V (L.scale L.k) :=
    fun _ hi _ hj => h.fineSmall.resolve (m.fit _ hi).2 (m.fit _ hj).2
  obtain ⟨a,ha,T,t,p,g,cmp⟩ := select_order S C X Y U V h.steps h.length h.shrink x y
    (fun _ hi e => no _ hi (.inl e))
  have l (i) (hi : i ∈ T) :=
    (h.first a ha).lt (m.fit _ (t hi)).1 (m.fit _ (t hi)).2 (long _ (t hi))
  have both (i j) (v : Pivot T X Y (L.tile a) (L.pre a) i j) :
      endCell X Y (L.tile a) i=endCell X Y (L.tile a) j := by
    by_contra e
    have z : i ∈ directions T := (mem_product.mp (mem_filter.mp v.1).1).1
    exact no i.1 (t (mem_product.mp z).1) (.inr ⟨a,ha,i.2,j,v.grow t,e⟩)
  obtain ⟨A,s,q,w⟩ := pack_order (m.sub t) (h.second a ha) (h.prep a ha) l both
    (boxed (m.sub t) (h.first a ha) (h.tiles a ha) (h.close a ha) g cmp) (L.final a) r
  have u := Subset.trans s t
  refine ⟨a,ha,A,u,?_,w⟩
  have z := (Nat.le_div_iff_mul_le dp).mpr (show #(S \ T)*d ≤ #S by rwa [Nat.mul_comm])
  have := card_sdiff_add_card_eq_card t
  have := card_sdiff_add_card_eq_card s
  have := card_sdiff_add_card_eq_card u
  unfold loss
  omega

theorem packing_choice [DecidableEq ι] (h : Fits L n d) (dp : 0<d) (m : Matching S X Y n)
    (long : ∀ i ∈ S, level L.outer (X i)<level L.outer (Y i)) (r : ℕ) :
    ∃ a < L.k, ∃ A ⊆ S,
      #(S \ A) ≤ #(L.available S X Y)+#S/d+L.loss a r ∧ L.Arranged A X Y a r := by
  classical
  let B := L.available S X Y
  have b : B ⊆ S := filter_subset _ _
  let T := S \ B
  have t : T ⊆ S := sdiff_subset
  have no (i) (hi : i ∈ T) (hit : L.Hit T X Y i) : False :=
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨t hi,hit.mono t⟩)
  obtain ⟨a,ha,A,s,z,w⟩ := h.arrange dp (m.sub t) (fun _ hi => long _ (t hi)) no r
  have u := Subset.trans s t
  refine ⟨a,ha,A,u,?_,w⟩
  have c : #T+#B=#S := card_sdiff_add_card_eq_card b
  have := card_sdiff_add_card_eq_card s
  have := card_sdiff_add_card_eq_card u
  have : #T/d ≤ #S/d := Nat.div_le_div_right (card_le_card t)
  change _ ≤ #B+#S/d+L.loss a r
  omega
end Ladder
end CycleLengths.Shorten
