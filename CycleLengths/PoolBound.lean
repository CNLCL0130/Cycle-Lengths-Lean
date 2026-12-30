import CycleLengths.Offenders
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {P R : Row} {big : ℕ → Row} {dest₀ : ℕ → ℕ} {dense : ℕ → Prop}

variable {K E : ℚ}
open scoped Classical


def Contributes (H B : Row) (L : ℕ) (K v E : ℚ) (X : Row) :=
  (#X:ℚ) ≤ L*balance H X+v ∧ (K+1)*#(X ∩ B) ≤ K*balance H X+E

lemma contribute_all (I : Row) (far : ∀ a c, a ≠ c → Disjoint (pieces a) (pieces c))
    (h : ∀ a ∈ I, Contributes H B L K v E (pieces a)) :
    Contributes H B L K (#I*v) (#I*E) (I.biUnion pieces) := by
  induction I using Finset.induction_on with
  | empty => simp [Contributes,balance]
  | @insert a I ha ih =>
    have x := h a (mem_insert_self _ _)
    have y := ih fun _ m => h _ (mem_insert_of_mem m)
    have d : Disjoint (pieces a) (I.biUnion pieces) := by
      apply disjoint_left.mpr
      intro i hi h'
      obtain ⟨c,k,b⟩ := mem_biUnion.mp h'
      exact disjoint_left.mp (far a c (fun e => ha (e ▸ k))) hi b
    rw [Contributes,biUnion_insert,card_insert_of_not_mem ha,balance_union d,card_union_of_disjoint d,
      union_inter_distrib_right,card_union_of_disjoint (d.mono inter_subset_left inter_subset_left)]
    push_cast
    constructor
    · linarith [x.1,y.1]
    linarith [x.2,y.2]

def poolCost (L w : ℕ) (K v E : ℚ) (p c : ℕ) : ℚ :=
  L*((K+1)*(p+c*(4*(w:ℚ)+2))+c*E)+c*v

lemma Zoning.pool_bound (z : Zoning H σ M F r m S tag dest₀ pieces big) (s : Board n H σ)
    (l : Influx H σ w P S) (k : 0 ≤ K)
    (h : ∀ a ∈ offending S σ tag dest₀ dense,
      Contributes H (entersD S σ dest₀ dense) L K v E (pieces a)) :
    let I := offending S σ tag dest₀ dense
    ((#(I.biUnion pieces)):ℚ) ≤ poolCost L w K v E #P #I := by
  intro I
  have q := z.pool_upper s l dense
  obtain ⟨x,y⟩ := contribute_all I (fun _ _ t => (z.sep _ _ t).dis) h
  let X := I.biUnion pieces
  have b : balance H X ≤ (K+1)*(#P+#I*(4*(w:ℚ)+2))+#I*E := by
    unfold X I at *
    linarith [mul_le_mul_of_nonneg_left q (by linarith : 0 ≤ K+1)]
  exact x.trans (add_le_add (mul_le_mul_of_nonneg_left b (by positivity)) le_rfl)

lemma Influx.shrink (l : Influx H σ w P S) (R : Row) : Influx H σ w (P ∪ (S \ R)) R := by
  intro i hi
  by_cases t : i ∈ R
  · exact .inr (.inr t)
  rcases l _ hi with p|p|p
  · exact .inl (mem_union_left _ p)
  · exact .inr (.inl p)
  exact .inl (mem_union_right _ (mem_sdiff.mpr ⟨p,t⟩))

theorem Zoning.reduce (z : Zoning H σ M F r m S tag dest₀ pieces big) (s : Board n H σ)
    (o : Barrier H σ M F ε r m u) (l : Influx H σ w P S)
    (good : ∀ c, dense c → DenseSide H ε L v (part S dest₀ c)) (k : 0 ≤ K)
    (h : ∀ a ∈ offending S σ tag dest₀ dense,
      Contributes H (entersD S σ dest₀ dense) L K v E (pieces a)) :
    ∃ R ⊆ S, (#(S \ R):ℚ) ≤ 2*poolCost L w K v E #P #(offending S σ tag dest₀ dense) ∧
      Roles H σ M F ε r m w L u v (P ∪ (S \ R)) R tag pieces := by
  let X := (offending S σ tag dest₀ dense).biUnion pieces
  let R := stripHigh S X σ
  have sub : R ⊆ S := filter_subset _ _
  obtain ⟨p,b⟩ := z.pool_route s dense
  refine ⟨R,sub,?_,p.roles s o (l.shrink R) ?_ b⟩
  · have e : (#(S \ R):ℚ) ≤ 2*#X := by exact_mod_cast stripHigh_size s S X
    exact e.trans (mul_le_mul_of_nonneg_left (z.pool_bound s l k h) (by norm_num))
  intro c hc i hi j hj
  exact good c hc _ (mem_filter.mpr ⟨sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
    _ (mem_filter.mpr ⟨sub (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
end CycleLengths.Shorten
