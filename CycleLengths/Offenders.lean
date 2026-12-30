import CycleLengths.Zoning
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {P R : Row} {big : ℕ → Row} {dest₀ : ℕ → ℕ} {dense : ℕ → Prop}

variable {K E : ℚ}
open scoped Classical

def unruly (S : Row) (σ tag dest₀ : ℕ → ℕ) (dense : ℕ → Prop) (i : ℕ) :=
  ¬dense (dest₀ i) ∧ ¬(dense (dest₀ (σ i)) ∧ ∀ j ∈ S, tag j=tag i → dest₀ (σ j)=dest₀ (σ i))

noncomputable def offending (S : Row) (σ tag dest₀ : ℕ → ℕ) (dense : ℕ → Prop) :=
  (S.filter (unruly S σ tag dest₀ dense)).image tag

noncomputable def entersD (S : Row) (σ dest₀ : ℕ → ℕ) (dense : ℕ → Prop) :=
  S.filter fun i => dense (dest₀ (σ i))


lemma Board.internal (s : Board n H σ) (X : Row) : balance H X ≤ #(inbound H σ X) := by
  have sub : X ∩ H ⊆ (X \ H).image σ ∪ inbound H σ X := by
    intro i hi
    by_cases l : σ i ∈ X
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨l,s.tail _ (mem_inter.mp hi).2⟩,s.inv i⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,l⟩)
  rw [balance,sub_le_iff_le_add,add_comm]
  exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))

def leaking (σ : ℕ → ℕ) (w : ℕ) (X : Row) := X.filter fun i => σ i ∉ X ∧ apart i (σ i) ≤ w

lemma Solid.leak (s : Solid X) (σ w) : #(leaking σ w X) ≤ 4*w+2 := by
  rcases X.eq_empty_or_nonempty with h|h
  · simp [h,leaking]
  refine (card_le_card ?_).trans (cuts_size w (X.min' h) (X.max' h))
  intro i hi
  obtain ⟨x,y,z⟩ := mem_filter.mp hi
  exact near_if_short (mem_Icc.mpr ⟨X.min'_le _ x,X.le_max' _ x⟩)
    (fun k => y (s _ (X.min'_mem h) _ (X.max'_mem h) k)) z

lemma Zoning.pool_upper (z : Zoning H σ M F r m S tag dest₀ pieces big) (s : Board n H σ)
    (l : Influx H σ w P S) (dense : ℕ → Prop) :
    let I := offending S σ tag dest₀ dense
    let X := I.biUnion pieces
    balance H X ≤ #(X ∩ entersD S σ dest₀ dense)+(#P:ℚ)+#I*(4*(w:ℚ)+2) := by
  intro I X
  let U := I.biUnion fun a => leaking σ w (pieces a)
  have size : #U ≤ #I*(4*w+2) :=
    card_biUnion_le.trans ((sum_le_sum fun a _ => (z.fine a).convex.leak σ w).trans (by simp))
  have sub : inbound H σ X ⊆ X ∩ entersD S σ dest₀ dense ∪ P ∪ U := by
    intro i hi
    have x := in_inbound hi
    have y := (mem_filter.mp hi).2
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp x
    rcases l _ (mem_inter.mp (mem_filter.mp hi).1).2 with p|p|p
    · exact mem_union_left _ (mem_union_right _ p)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr
        ⟨h,fun m => y (mem_biUnion.mpr ⟨a,ha,m⟩),p⟩⟩)
    have q := (z.safe _ p).1
    refine mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨x,mem_filter.mpr ⟨p,?_⟩⟩))
    by_contra g
    obtain ⟨j,hj,e⟩ := mem_image.mp ha
    obtain ⟨t,b⟩ := mem_filter.mp hj
    have d := z.align p t ((z.unique p h).trans e.symm)
    have k : unruly S σ tag dest₀ dense (σ i) :=
      ⟨g,fun w => b.1 (by rw [← d,← s.inv i];exact w.1)⟩
    exact y (mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨q,k⟩),(z.home _ q).1⟩)
  apply (s.internal X).trans
  exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) size))

lemma Zoning.pool_route (z : Zoning H σ M F r m S tag dest₀ pieces big) (s : Board n H σ)
    (dense : ℕ → Prop) :
    let X := (offending S σ tag dest₀ dense).biUnion pieces
    let R := stripHigh S X σ
    Zoning H σ M F r m R tag dest₀ pieces big ∧ Routed R σ tag dest₀ dense := by
  intro X R
  have t : R ⊆ S := filter_subset _ _
  refine ⟨z.sub t ?_,?_⟩
  · intro i hi
    obtain ⟨h,k,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(z.safe _ h).1,e,by rwa [s.inv]⟩
  intro i hi h
  have d : ¬unruly S σ tag dest₀ dense i := fun k => (mem_filter.mp hi).2.1
    (mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨t hi,k⟩),(z.home _ (t hi)).1⟩)
  have b := of_not_not (fun e => d ⟨h,e⟩)
  exact ⟨b.1,fun _ l => b.2 _ (t l)⟩
end CycleLengths.Shorten
