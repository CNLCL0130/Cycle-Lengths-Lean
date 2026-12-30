import CycleLengths.BadChoices
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι : Type*} {S : Finset ι} {X Y : ι → ℕ} {s b k a : ℕ} {i j : ι}

/-- At an even place, the second coordinate is below every later one. -/
def zig (s a x y : ℕ) := if a%2=0 then x+s ≤ y else y+s ≤ x

def trail (S : Finset ι) (X Y : ι → ℕ) (s k : ℕ) (i : ι) :=
  ∃ p : ℕ → ι, p k=i ∧ (∀ a ≤ k, p a ∈ S) ∧
    ∀ a c, a < c → c ≤ k →
      X (p a)+s ≤ X (p c) ∧ zig s a (Y (p a)) (Y (p c))

noncomputable def depths (S : Finset ι) (X Y : ι → ℕ) (s : ℕ) (i : ι) : Row := by
  classical
  exact (range 10).filter (fun k => trail S X Y s k i)

noncomputable def zRank (S : Finset ι) (X Y : ι → ℕ) (s : ℕ) (i : ι) :=
  (depths S X Y s i).sup id

theorem trail.bound (t : trail S X Y s k i) (h : k ≤ 9) : k ≤ zRank S X Y s i := by
  classical
  exact le_sup (f:=id) (show k ∈ depths S X Y s i from mem_filter.mpr ⟨mem_range.mpr (by omega),t⟩)

theorem zRank_le (S : Finset ι) (X Y : ι → ℕ) (s : ℕ) (i : ι) :
    zRank S X Y s i ≤ 9 := by
  classical
  apply Finset.sup_le
  intro k hk
  have := mem_range.mp (mem_filter.mp hk).1
  exact Nat.le_of_lt_succ this

theorem rank_trail (h : i ∈ S) (X Y s) : trail S X Y s (zRank S X Y s i) i := by
  classical
  let D := depths S X Y s i
  have zero : trail S X Y s 0 i := ⟨fun _ => i,rfl,fun _ _ => h,by intros;omega⟩
  have pos : D.Nonempty := ⟨0,mem_filter.mpr ⟨by simp,zero⟩⟩
  obtain ⟨k,hk,m⟩ := exists_max_image D id pos
  have eq : zRank S X Y s i=k := le_antisymm (Finset.sup_le m) (le_sup (f:=id) hk)
  rw [eq]
  exact (mem_filter.mp hk).2

lemma zig.mono {x y : ℕ} (z : zig s a x y) (low : b ≤ s) : zig b a x y := by
  unfold zig at *
  split at z <;> split <;> omega

lemma zRank_mono (h : i ∈ S) (X Y) (low : b ≤ s) : zRank S X Y s i ≤ zRank S X Y b i := by
  obtain ⟨p,eq,mem,v⟩ := rank_trail h X Y s
  apply trail.bound _ (zRank_le _ _ _ _ _)
  refine ⟨p,eq,mem,fun a c ac ck => ?_⟩
  obtain ⟨l,r⟩ := v a c ac ck
  exact ⟨by omega,r.mono low⟩

def close (s b : ℕ) (x y : ℕ) := x+b ≤ y+s ∧ y+b ≤ x+s

lemma close.symm {x y : ℕ} (h : close s b x y) : close s b y x := ⟨h.2,h.1⟩

lemma trail.shift (t : trail S X Y s k i) (m : j ∈ S) (low : b ≤ s)
    (x : close s b (X i) (X j)) (y : close s b (Y i) (Y j)) :
    trail S X Y b k j := by
  obtain ⟨p,rfl,mem,v⟩ := t
  refine ⟨fun a => if a=k then j else p a,by simp,fun a ak => ?_,?_⟩
  · dsimp only
    split
    · exact m
    exact mem _ ak
  intro a c ac ck
  simp only [if_neg (show a ≠ k by omega)]
  obtain ⟨l,r⟩ := v a c ac ck
  by_cases e : c=k
  · subst c
    rw [if_pos rfl]
    unfold close at x y
    refine ⟨by omega,?_⟩
    unfold zig at *
    split at r <;> split <;> omega
  rw [if_neg e]
  exact ⟨by omega,r.mono low⟩

lemma trail.extend (t : trail S X Y s k i) (m : j ∈ S) (low : b ≤ s)
    (y : close s b (Y i) (Y j)) (u : X i+b ≤ X j) (z : zig b k (Y i) (Y j)) :
    trail S X Y b (k+1) j := by
  obtain ⟨p,rfl,mem,v⟩ := t
  refine ⟨fun a => if a=k+1 then j else p a,by simp,fun a ak => ?_,?_⟩
  · dsimp only
    split
    · exact m
    exact mem _ (by omega)
  intro a c ac ck
  simp only [if_neg (show a ≠ k+1 by omega)]
  by_cases e : c=k+1
  · subst c
    rw [if_pos rfl]
    by_cases eq : a=k
    · subst a;exact ⟨u,z⟩
    obtain ⟨l,r⟩ := v a k (by omega) le_rfl
    unfold close at y
    refine ⟨by omega,?_⟩
    unfold zig at *
    split at r <;> split <;> omega
  rw [if_neg e]
  obtain ⟨l,r⟩ := v a c ac (by omega)
  exact ⟨by omega,r.mono low⟩

theorem stable_order (hi : i ∈ S) (hj : j ∈ S) (low : b ≤ s)
    (f : zRank S X Y b i = zRank S X Y s i) (g : zRank S X Y b j = zRank S X Y s j)
    (cap : ¬trail S X Y s 9 i) (x : close s b (X i) (X j)) (y : close s b (Y i) (Y j)) :
    zRank S X Y s i = zRank S X Y s j ∧
      (X i+b ≤ X j → ¬zig b (zRank S X Y s i) (Y i) (Y j)) := by
  have ti := rank_trail hi X Y s
  have tj := rank_trail hj X Y s
  have p := (ti.shift hj low x y).bound (zRank_le _ _ _ _ _)
  have q := (tj.shift hi low x.symm y.symm).bound (zRank_le _ _ _ _ _)
  rw [g] at p
  rw [f] at q
  refine ⟨le_antisymm p q,?_⟩
  intro l z
  have w : zRank S X Y s i ≠ 9 := by intro e;rw [e] at ti;exact cap ti
  have := zRank_le S X Y s i
  have d := (ti.extend hj low y l z).bound (by omega)
  omega
end CycleLengths.Shorten
