import CycleLengths.TransferNu
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G (n+1)} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

variable {p q : ℕ → ℕ}

variable {F : C.Forest} {A B : Row}

open Segment (Edge left right Threes)
variable {S H : Finset Edge} {i₀ j₀ e : Edge}

theorem plain_cycle [Fintype V] (d r a : ℕ) (dp : 0<d) (w : Threshold.{v} 0 d r a)
    (b : a ≤ n+1) (cap : ∀ i ∈ F.centres, F.size i ≤ (n+1)/r) :
    ∃ A, C.Many A ∧ PlainData (n+1) #(spectrum G) #A ((n+1)/d) := by
  obtain ⟨big,len,applyChange⟩ := w _ b
  obtain ⟨f,u⟩ := Stars.orient F (fun _ _ h => ⟨h.1.symm,h.2.symm⟩)
  have all : F.zone F.centres=range (n+1) := by
    apply filter_true_of_mem
    intro x hx
    have v := mem_range.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (F.bound x v),F.idem x v⟩
  have bound := u.heads cap
  rw [all] at bound
  have sk (i) (hi : i ∈ range (n+1)) : InnerEdge (originalLine C) i (f i) := by
    obtain ⟨h,k⟩ := u.chord i (mem_range.mp hi)
    exact ⟨by omega,h⟩
  obtain ⟨t,a',N,E,Y,h,j,l,g,rule,v⟩ := applyChange (originalLine C) (range (n+1)) ∅ ∅ f
    (Subset.refl _) (fun _ h => mem_range.mpr (u.bd _ (mem_range.mp h))) bound sk
    (empty_subset _) (by simp) (empty_subset _) (disjoint_empty_right _)
  obtain ⟨A,ha,c⟩ := transfer_nu v.indexed v.path (by omega)
  have o := original_closes C
  have := v.order
  have sz : 2 ≤ N.length := by omega
  have early := more_cycles v o sz
  obtain ⟨one,two⟩ := plain_cut rule v.suitable (o.path v.path) (by omega) v.scheme
  rw [show N.length-1+1=N.length by omega] at one two
  have x := v.loss
  simp only [card_range,card_empty,empty_inter] at x
  have := v.few
  have := v.path.size
  have := error_room dp big
  have : N.length/(2*d) ≤ (n+1)/(2*d) := Nat.div_le_div_right (by omega)
  exact ⟨A,ha,#(dropped n N),large G N.length,small G N.length,#Y,Segment.nu v.path.path.chords,
    (total _).le,by omega,by omega,by omega,by omega,by omega⟩

theorem plain_estimates : PlainEstimates.{v} := by
  intro d dp
  obtain ⟨r,a,pos,w⟩ := thresholds.{v} 0 d dp
  refine ⟨r,a,pos,?_⟩
  intro V _ G n _ hn C F t
  cases n with
  | zero => have := C.pos;omega
  | succ n => exact plain_cycle d r a dp w hn t
end CycleLengths.Cutting
