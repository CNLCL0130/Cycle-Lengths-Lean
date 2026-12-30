import CycleLengths.SurveyCount
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {P R : Row} {big : ℕ → Row} {dest₀ : ℕ → ℕ} {dense : ℕ → Prop}

variable {K E : ℚ}
open scoped Classical
variable {G : Row} {C N Q : ℕ}

variable {J₀ Z₀ : ℕ}

def fitColor (X P : Row) (σ dest₀ : ℕ → ℕ) (S : Row) (C J₀ d i : ℕ) :=
  #(X ∩ P)+J₀ ≤ d ∧ activeColor C X (paint S σ dest₀ (dest₀ (σ i)))

noncomputable def inactive (n t C J₀ d : ℕ) (S P : Row) (σ dest₀ : ℕ → ℕ) :=
  S.filter fun i => ¬fitColor (Mesh.block n (label n t) (label n t i)) P σ dest₀ S C J₀ d i

lemma cell_inactive (a : ℕ) (small : 2*J₀ ≤ d) (bound : ∀ i ∈ S, dest₀ (σ i)<N)
    (size : #(Mesh.block n (label n t) a) ≤ Z₀*d) :
    let X := Mesh.block n (label n t) a
    C*#(X ∩ inactive n t C J₀ d S P σ dest₀) ≤ 4*N*#X+2*C*Z₀*#(X ∩ P) := by
  intro X
  by_cases e : #(X ∩ P)+J₀ ≤ d
  · let f := fun c => if activeColor C X (paint S σ dest₀ c) then (∅ : Row)
      else X ∩ paint S σ dest₀ c
    have m (c) : C*#(f c) ≤ 4*#X := by
      unfold f
      split
      · simp
      rename_i h
      exact (lt_of_not_ge h).le
    have sub : X ∩ inactive n t C J₀ d S P σ dest₀ ⊆ (range N).biUnion f := by
      intro i hi
      obtain ⟨x,h⟩ := mem_inter.mp hi
      obtain ⟨l,k⟩ := mem_filter.mp h
      have q : label n t i=a := (mem_filter.mp x).2
      rw [q] at k
      have y : ¬activeColor C X (paint S σ dest₀ (dest₀ (σ i))) := fun h => k ⟨e,h⟩
      refine mem_biUnion.mpr ⟨_,mem_range.mpr (bound _ l),?_⟩
      rw [show f (dest₀ (σ i))=X ∩ paint S σ dest₀ (dest₀ (σ i)) from if_neg y]
      exact mem_inter.mpr ⟨x,mem_filter.mpr ⟨l,rfl⟩⟩
    apply (Nat.mul_le_mul_left C ((card_le_card sub).trans card_biUnion_le)).trans
    rw [mul_sum]
    apply (sum_le_sum (fun c _ => m c)).trans
    simp only [sum_const,card_range,smul_eq_mul]
    exact (show N*(4*#X)=4*N*#X by ring).le.trans (Nat.le_add_right _ _)
  have h : d ≤ 2*#(X ∩ P) := by omega
  have y := size.trans (Nat.mul_le_mul_left _ h)
  apply le_trans (Nat.mul_le_mul_left C ((card_le_card inter_subset_left).trans y))
  exact (show C*(Z₀*(2*#(X ∩ P)))=2*C*Z₀*#(X ∩ P) by ring).le.trans (Nat.le_add_left _ _)

lemma count_tiling {V : Finset Row} (t : Tiling V X) (A) :
    ∑ I ∈ V, #(I ∩ A) = #(X ∩ A) := by
  have eq : X ∩ A=V.biUnion (fun I => I ∩ A) := by
    rw [← t.union]
    ext i
    simp only [mem_inter,mem_biUnion,id]
    exact ⟨fun ⟨⟨j,k,l⟩,w⟩ => ⟨j,k,l,w⟩,fun ⟨j,k,l,w⟩ => ⟨⟨j,k,l⟩,w⟩⟩
  rw [eq,card_biUnion]
  intro a ha b hb ne
  exact (t.dis ha hb ne).mono inter_subset_left inter_subset_left

theorem inactive_count (hn : 0<n) (p : 0<t) (small : 2*J₀ ≤ d) (fit : S ⊆ range n)
    (bound : ∀ i ∈ S, dest₀ (σ i)<N) (size : ∀ a<t, #(Mesh.block n (label n t) a) ≤ Z₀*d) :
    C*#(inactive n t C J₀ d S P σ dest₀) ≤ 4*N*n+2*C*Z₀*#P := by
  let A := inactive n t C J₀ d S P σ dest₀
  have l := grid_tiling hn p
  have step (X) (h : X ∈ grid n t) :
      C*#(X ∩ A) ≤ 4*N*#X+2*C*Z₀*#(X ∩ P) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact cell_inactive _ small bound (size _ (mem_range.mp ha))
  have k := sum_le_sum step
  rw [← mul_sum,count_tiling l A,inter_eq_right.mpr (Subset.trans (filter_subset _ _) fit : A ⊆ range n),
    sum_add_distrib,← mul_sum,l.total,card_range,← mul_sum,count_tiling l P] at k
  exact k.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card inter_subset_right)) _)
end CycleLengths.Shorten
