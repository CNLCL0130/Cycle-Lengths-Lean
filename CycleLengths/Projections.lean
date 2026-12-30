import CycleLengths.TrimEach
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι κ : Type*} {S A : Finset ι} {X Y : ι → ℕ} {C : ι → κ}
  {b r n : ℕ} {D F : Row} {O : κ → Bool} {i j : ι}

def Isolated (S : Finset ι) (C : ι → κ) (X Y : ι → ℕ) (r : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ u ∈ S, ∀ v ∈ S, C i=C j → C u=C v →
    C i ≠ C u → X i ≤ Y u → X j+r<Y v

structure ApartBoxes (S : Finset ι) (C : ι → κ) (X Y : ι → ℕ) (r : ℕ) : Prop where
  left : Isolated S C X X r
  right : Isolated S C Y Y r
  lr : Isolated S C X Y r
  rl : Isolated S C Y X r
  gap : ∀ i ∈ S, ∀ j ∈ S, C i=C j → X i+r<Y j

lemma Isolated.sub (h : Isolated S C X Y r) (s : A ⊆ S) : Isolated A C X Y r :=
  fun _ a _ b _ c _ d => h _ (s a) _ (s b) _ (s c) _ (s d)

lemma ApartBoxes.sub (h : ApartBoxes S C X Y r) (s : A ⊆ S) : ApartBoxes A C X Y r :=
  ⟨h.left.sub s,h.right.sub s,h.lr.sub s,h.rl.sub s,fun _ a _ b => h.gap _ (s a) _ (s b)⟩

lemma Isolated.single [DecidableEq κ] (h : Isolated S C X X r) (D : Row) : SingleAt S C X D := by
  intro t _ i _ j _ m p
  obtain ⟨a,ha,b,hb,u,v⟩ := m
  obtain ⟨c,hc,d,hd,w,z⟩ := p
  simp only [cluster,mem_filter] at ha hb hc hd
  by_contra ne
  have := h _ ha.1 _ hb.1 _ hd.1 _ hc.1 (ha.2.trans hb.2.symm)
    (hd.2.trans hc.2.symm) (by rwa [ha.2,hd.2]) (by omega)
  omega

lemma square_isolated (col : ∀ i ∈ S, ∀ j ∈ S, C i=C j → level D (X i)=level D (X j))
    (row : ∀ i ∈ S, ∀ j ∈ S, C i=C j → level D (Y i)=level D (Y j))
    (clear : ∀ i ∈ S, X i ∉ strips D (b+r))

    (sep : ∀ i ∈ S, ∀ j ∈ S, C i ≠ C j → level D (X i)=level D (Y j) →
      ∀ u ∈ S, ∀ v ∈ S, C i=C u → C j=C v → X i ≤ Y j → X u+r<Y v) :
    Isolated S C X Y r := by
  intro i hi j hj u hu v hv e f ne le
  have h := level_mono D le
  rcases lt_or_eq_of_le h with l|l
  · rw [col _ hi _ hj e,row _ hu _ hv f] at l
    obtain ⟨t,ht,z,w⟩ := level_lt.mp l
    have := away (clear j hj) ht z
    omega
  exact sep _ hi _ hu ne l _ hj _ hv e f le

structure Dedicated (S : Finset ι) (C : ι → κ) (X Y : ι → ℕ) (D : Row) : Prop where
  first : ∀ i ∈ S, ∀ j ∈ S, level D (X i)=level D (X j) → C i=C j
  last : ∀ i ∈ S, ∀ j ∈ S, level D (Y i)=level D (Y j) → C i=C j
  both : ∀ i ∈ S, ∀ j ∈ S, level D (X i) ≠ level D (Y j)
  le : ∀ i ∈ S, X i ≤ Y i

lemma Dedicated.sub (h : Dedicated S C X Y D) (s : A ⊆ S) : Dedicated A C X Y D :=
  ⟨fun _ a _ c => h.first _ (s a) _ (s c),fun _ a _ c => h.last _ (s a) _ (s c),
   fun _ a _ c => h.both _ (s a) _ (s c),fun _ a => h.le _ (s a)⟩

theorem preliminary (d : Dedicated S C X Y D) (h : margins S X Y D (b+r))
    (x : Split S C X Y O D r) (y : Split S C Y X O D r) :
    ApartBoxes S (square C X Y D) X Y r := by
  let B := square C X Y D
  have col (i) (_ : i ∈ S) (j) (_ : j ∈ S) (eq : B i=B j) := (square_status eq).2.1
  have row (i) (_ : i ∈ S) (j) (_ : j ∈ S) (eq : B i=B j) := (square_status eq).2.2
  have m (i) (hi : i ∈ S) := (h _ hi).1
  have p (i) (hi : i ∈ S) := (h _ hi).2
  have main : Separated S C X Y O D r := fun _ hi _ hj => square_spans h x y hi hj
  refine ⟨square_isolated col col m ?_,square_isolated row row p ?_,
    square_isolated col row m ?_,square_isolated row col p ?_,?_⟩
  · intro i hi j hj ne l u hu v hv e f le
    have base := d.first _ hi _ hj l
    have w := (separate_clusters main hi hj base ne le).2.2
    rw [e,f, (square_status e).1] at w
    exact (main _ hu _ hv ((square_status e).1.symm.trans (base.trans (square_status f).1)) w).1
  · intro i hi j hj ne l u hu v hv e f le
    have g : Separated S C Y X O D r :=
      fun _ a _ c => square_spans (fun _ z => (h _ z).symm) y x a c
    have swap (a : ι) : square C Y X D a=((B a).1,(B a).2.2,(B a).2.1) := rfl
    have ne' : square C Y X D i ≠ square C Y X D j := by
      intro eq
      obtain ⟨a,b,c⟩ := square_status eq
      exact ne (Prod.ext a (Prod.ext c b))
    have base := d.last _ hi _ hj l
    have w := (separate_clusters g hi hj base ne' le).2.2
    rw [swap i,swap j] at w
    unfold B at w
    rw [e,f,(square_status e).1] at w
    exact (g _ hu _ hv ((square_status e).1.symm.trans (base.trans (square_status f).1)) w).1
  · exact fun _ hi _ hj _ eq => False.elim (d.both _ hi _ hj eq)
  · exact fun _ hi _ hj _ eq => False.elim (d.both _ hj _ hi eq.symm)
  intro i hi j hj e
  have t := lt_of_le_of_ne (level_mono D (d.le _ hi)) (d.both _ hi _ hi)
  rw [row _ hi _ hj e] at t
  obtain ⟨_,a,z,v⟩ := level_lt.mp t
  have := away (m _ hi) a z
  omega
end CycleLengths.Shorten
