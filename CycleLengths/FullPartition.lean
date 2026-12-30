import CycleLengths.KeptChords
namespace CycleLengths.Shorten
open Finset Mesh Arrangement SimpleGraph
universe v
variable {α : Type v} {Γ : SimpleGraph α} {n : ℕ} {Q : Segment Γ n}
  {T M P Y : Row} {N : List ℕ} {E H : LinksSet} {f : ℕ → ℕ} {d t a h j l g : ℕ}

lemma Change.complete (c : Change Q T M P f d t a N E Y h j l g)
    (sub : arrowsE T f ⊆ H) (p : 0<t) :
    E ⊆ H ∧ Partitioned N H Y h t a := by
  obtain ⟨A,I,J,K,u,w,z,_,v⟩ := c.rows
  have b : 0<N.length := by have := c.order;omega
  obtain ⟨B,r,eq,s⟩ := v.complete p (c.suitable _ u _ w _ z) b
  obtain ⟨R,m,x,y⟩ := r.restrict b
  exact ⟨c.arrows.trans sub,R,m.trans sub,I ∪ B,A,J,K,y,x,eq,s⟩

/-- H is the supplied unmarked chord set. The degree bound suffices even when
the components of H are more general than stars. Every used or retained unmarked
chord belongs to H, and the partition now includes every position of the path. -/
theorem lemma3_3_full (d t a m₀ : ℕ) (dp : 0<d) (tp : 0<t) :
    ∃ C : ℕ, 0<C ∧ ∀ n r : ℕ, C*(r+1) ≤ n+1 →
    ∀ {α : Type v} {Γ : SimpleGraph α} (Q : Segment Γ n) (T M P : Row) (H : LinksSet),
      T ⊆ range (n+1) → (∀ i ∈ T, ∃ j ∈ T, edge i j ∈ H ∧ InnerEdge Q i j) →
      (∀ j, #(T.filter (fun i => edge i j ∈ H)) ≤ r) → M ⊆ range (n+1) → #M ≤ m₀ →
      P ⊆ range (n+1) → Disjoint T P →
      ∃ f N E Y h j l g, Change Q T M P f d t a N E Y h j l g ∧
        E ⊆ H ∧ Partitioned N H Y h t a := by
  obtain ⟨C,cp,v⟩ := lemma3_3.{v} d t a m₀ dp
  refine ⟨C,cp,?_⟩
  intro n r size α Γ Q T M P H fit incident deg marks count leaves dis
  choose! f stay picked actual using incident
  have cap (y) : #(heads T f {y}) ≤ r := by
    apply le_trans _ (deg y)
    apply card_le_card
    intro i hi
    obtain ⟨u,m⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨u,mem_singleton.mp m ▸ picked i u⟩
  have sub : arrowsE T f ⊆ H := by
    intro x hx
    obtain ⟨i,m,rfl⟩ := mem_image.mp hx
    exact picked i m
  obtain ⟨N,E,Y,h,j,l,g,c⟩ := v n r size Q T M P f fit stay cap actual marks count leaves dis
  exact ⟨f,N,E,Y,h,j,l,g,c,c.complete sub tp⟩
end CycleLengths.Shorten
