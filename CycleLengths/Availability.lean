import CycleLengths.DualDense
namespace CycleLengths.Shorten
open Finset Mesh
variable {T H X Y Z W A B I J U M F : Row} {f σ ρ : ℕ → ℕ}
    {n r i j x y z a b c d e k g h m t : ℕ} {p q : Bool} {ε η u v : ℚ}
variable {S : Row} {w L : ℕ}
variable {tag : ℕ → ℕ} {pieces : ℕ → Row} {D : Row}
variable {P R : Row} {big : ℕ → Row} {dest₀ : ℕ → ℕ} {dense : ℕ → Prop}

variable {K E : ℚ}
open scoped Classical

variable {G : Row} {C : ℕ}

def Available (A : Row) (σ : ℕ → ℕ) (r w C : ℕ) (G : Row) :=
  ∀ U : Row, ∃ D : Row, #D ≤ 3*C*#U ∧
    ∀ x ∈ G, x ∉ D → ∃ j ∉ U, ∃ a b, Bracket A σ r w x j a b

lemma Available.flank (f : Available A σ r w C G) (l : x ∈ G) : flanked A σ r w x := by
  obtain ⟨D,c,h⟩ := f ∅
  simp only [card_empty,mul_zero,Nat.le_zero,card_eq_zero] at c
  obtain ⟨j,_,p⟩ := h _ l (by simp [c])
  exact ⟨_,p⟩

def avoidSize (C w b : ℕ) := (6*w+1)+(2*b+1)+3*C*(6*w+1)

lemma Duplex.exclusive (s : Board n H σ) (o : Barrier H σ M F ε r m u)
    (f : Duplex H σ M F ε r m L v X Y Z A B) (ep : 0 ≤ ε) (phase : follows r X Y Z)
    (z : r ≤ b) (limit : (L:ℚ)*(u+2*w+2)+2*v ≤ b)
    (size : avoidSize C w b < #(A ∩ G)) (fl : Available B σ r w C G) : False := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(A ∩ G) from (Nat.zero_le _).trans_lt size)
  obtain ⟨xa,xg⟩ := mem_inter.mp hx
  obtain ⟨i,a,b',p⟩ := fl.flank xg
  obtain ⟨D,d,h⟩ := fl (disk (3*w) i)
  let E := disk (3*w) x ∪ (disk b (σ x)).image σ ∪ D
  have e : #E ≤ avoidSize C w b := by
    have k := (card_union_le (disk (3*w) x) ((disk b (σ x)).image σ)).trans
      (Nat.add_le_add (disk_size _ _) (card_image_le.trans (disk_size _ _)))
    exact (card_union_le _ _).trans ((Nat.add_le_add k
      (d.trans (Nat.mul_le_mul_left _ (disk_size _ _)))).trans (by unfold avoidSize;rw [show 2*(3*w)=6*w by omega]))
  obtain ⟨y,hy,ne⟩ := not_subset.mp (show ¬ A ∩ G ⊆ E from fun t => not_le.mpr (e.trans_lt size) (card_le_card t))
  obtain ⟨ya,yg⟩ := mem_inter.mp hy
  have g : y ∉ disk (3*w) x := fun t => ne (mem_union_left _ (mem_union_left _ t))
  have l : σ y ∉ disk b (σ x) := fun t => ne (mem_union_left _
    (mem_union_right _ (mem_image.mpr ⟨_,t,s.inv _⟩)))
  obtain ⟨j,k,c,d',q⟩ := h _ yg (fun t => ne (mem_union_right _ t))
  rw [disk_mem] at g l k
  have far : r<apart (σ x) (σ y) := by unfold apart;omega
  have far' : tooFar L w u v (band (σ x) (σ y)) := by
    apply lt_of_le_of_lt limit
    rw [band_size]
    exact Nat.cast_lt.mpr (by unfold apart;omega)
  rcases le_total x y with a|a
  · exact f.conflict s o ep phase xa ya (by omega) far far' p q (by unfold apart;omega)
  exact f.conflict s o ep phase ya xa (by omega) (by unfold apart;omega)
    (by rw [band_symm];exact far') q p (by unfold apart;omega)

theorem Duplex.false_of_good (s : Board n H σ) (o : Barrier H σ M F ε r m u)
    (f : Duplex H σ M F ε r m L v X Y Z A B) (ep : 0 ≤ ε)
    (z : r ≤ b) (limit : (L:ℚ)*(u+2*w+2)+2*v ≤ b)
    (ma : avoidSize C w b < #(A ∩ G)) (mb : avoidSize C w b < #(B ∩ G))
    (a : Available A σ r w C G) (l : Available B σ r w C G) : False := by
  rcases cyclic_order f.xy f.xz f.yz with k|k
  · exact f.exclusive s o ep k z limit ma l
  exact f.swap.exclusive s o ep k z limit mb a

end CycleLengths.Shorten
