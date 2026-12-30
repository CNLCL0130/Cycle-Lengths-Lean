import CycleLengths.EarlierSeats
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G n} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

variable {p q : ℕ → ℕ}

def advance (n x : ℕ) := if x<n then x+1 else 0
def move (n x : ℕ) := if x=0 then n else x-1
def moved (n : ℕ) (X : Row) := X.image (move n)

lemma advance_move (h : x ≤ n) : advance n (move n x)=x := by
  unfold advance move;split_ifs <;> omega

lemma move_advance (h : x ≤ n) : move n (advance n x)=x := by
  unfold advance;split
  · simp [move]
  simp [move];omega

lemma move_le (h : x ≤ n) : move n x ≤ n := by unfold move;split <;> omega
lemma move_inj (u : x ≤ n) (v : y ≤ n) (e : move n x=move n y) : x=y :=
  (advance_move u).symm.trans ((congrArg (advance n) e).trans (advance_move v))

lemma move_lt (n : ℕ) (u : x ≠ 0) (v : y ≠ 0) : move n x < move n y ↔ x<y := by
  simp only [move,if_neg u,if_neg v];omega

def turn (o : Closes Q) : Segment G n where
  v i := Q.v (advance n i)
  inj i j x y h := by
    have e := Q.inj _ _ (by unfold advance;split <;> omega)
      (by unfold advance;split <;> omega) h
    exact (move_advance x).symm.trans ((congrArg (move n) e).trans (move_advance y))
  edge i x := by
    rw [advance,if_pos x,advance]
    split
    · exact Q.edge _ (by omega)
    rw [show i+1=n by omega];exact Adj.symm o

lemma turn_closes (o : Closes Q) (a : 0<n) : Closes (turn o) := by
  change G.Adj (Q.v (advance n 0)) (Q.v (advance n n))
  rw [advance,if_pos a,advance,if_neg (lt_irrefl _)]
  exact (Q.edge 0 a).symm

lemma turn_read (o : Closes Q) (h : i ≤ n) : (turn o).v (move n i)=Q.v i :=
  congrArg _ (advance_move h)

lemma moved_size (a : X ⊆ range (n+1)) : #(moved n X)=#X :=
  card_image_of_injOn fun _ h _ g => move_inj (Nat.le_of_lt_succ (mem_range.mp (a h)))
    (Nat.le_of_lt_succ (mem_range.mp (a g)))

lemma moved_dis (a : X ⊆ range (n+1)) (b : Y ⊆ range (n+1))
    (e : Disjoint X Y) : Disjoint (moved n X) (moved n Y) := by
  apply disjoint_left.mpr
  intro i hi m
  obtain ⟨x,h,rfl⟩ := mem_image.mp hi
  obtain ⟨y,g,eq⟩ := mem_image.mp m
  have z := move_inj (Nat.le_of_lt_succ (mem_range.mp (b g)))
    (Nat.le_of_lt_succ (mem_range.mp (a h))) eq
  exact disjoint_left.mp e h (z ▸ g)

lemma moved_piece (a : Piece n X) (b : 0 ∉ X) : Piece n (moved n X) := by
  refine ⟨a.ne.image _,?_,?_⟩
  · intro x hx y hy z hz
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨j,g,rfl⟩ := mem_image.mp hy
    have u : i ≠ 0 := fun e => b (e ▸ h)
    have v : j ≠ 0 := fun e => b (e ▸ g)
    simp only [mem_Icc,move,if_neg u,if_neg v] at hz
    exact mem_image.mpr ⟨z+1,a.solid _ h _ g (mem_Icc.mpr (by omega)),by simp [move]⟩
  intro x h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact mem_range.mpr (Nat.lt_succ_of_le (move_le (Nat.le_of_lt_succ (mem_range.mp (a.fit hi)))))

lemma moved_ahead (n : ℕ) (x : 0 ∉ X) (y : 0 ∉ Y) :
    Ahead (moved n X) (moved n Y) ↔ Ahead X Y := by
  have aux {i j} (a : i ∈ X) (b : j ∈ Y) := move_lt n
    (show i ≠ 0 from fun e => x (e ▸ a)) (show j ≠ 0 from fun e => y (e ▸ b))
  constructor
  · exact fun h _ u _ v => (aux u v).mp (h _ (mem_image_of_mem _ u) _ (mem_image_of_mem _ v))
  intro h i u j v
  obtain ⟨a,r,rfl⟩ := mem_image.mp u
  obtain ⟨b,s,rfl⟩ := mem_image.mp v
  exact (aux r s).mpr (h _ r _ s)

lemma moved_support (o : Closes Q) (a : X ⊆ range (n+1)) (b : Y ⊆ range (n+1))
    (z : 0 ∉ X) (w : Supports Q Y X) :
    Supports (turn o) (moved n Y) (moved n X) := by
  intro i u v
  obtain ⟨i,h,rfl⟩ := mem_image.mp u
  obtain ⟨j,g,e⟩ := mem_image.mp v
  have l := Nat.le_of_lt_succ (mem_range.mp (a h))
  have p := move_inj (Nat.le_of_lt_succ (mem_range.mp (b g))) l e
  subst j
  obtain ⟨k,m,x,y⟩ := w i h g
  refine ⟨_,mem_image_of_mem _ m,?_,?_⟩
  · have r : i ≠ 0 := fun e => z (e ▸ h)
    have s : k ≠ 0 := fun e => z (e ▸ m)
    simp only [move,if_neg r,if_neg s];omega
  rw [turn_read o l,turn_read o (Nat.le_of_lt_succ (mem_range.mp (a m)))]
  exact y
end CycleLengths.Cutting
