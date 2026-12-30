import CycleLengths.CoreArc
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}


lemma line_at (l : L.Nodup) (ad : a<d) (de : d<e) (ek : e<k) (kg : k<g)
    (gh : g<h) (hn : h<L.length) : InLine L (frameAt L .xyz a d e k g h) := by
  have a₁ : a<L.length := by omega
  have a₂ : d<L.length := by omega
  have a₃ : e<L.length := by omega
  have a₄ : k<L.length := by omega
  have a₅ : g<L.length := by omega
  refine ⟨entry_mem a₁,entry_mem a₂,entry_mem a₃,entry_mem a₄,entry_mem a₅,entry_mem hn,?_⟩
  simp only [frameAt,ports,pos_entry l a₁,pos_entry l a₂,pos_entry l a₃,
    pos_entry l a₄,pos_entry l a₅,pos_entry l hn]
  exact ⟨ad,de,ek,kg,gh⟩

lemma Eight.inline (o : Eight 0 a x y d e k g h) (l : L.Nodup)
    (dn : d<L.length) (kn : k<L.length) (hn : h<L.length) :
    ∃ r, InLine L (frameAt L r a d e k g h) := by
  obtain ⟨⟨u,v,w⟩,t,z,ord⟩ := o
  rcases ord with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact ⟨.xyz,line_at (a:=a) (d:=d) (e:=e) (k:=k) (g:=g) l (by omega) i t j z hn⟩
  · exact ⟨.yzx,line_at (a:=e) (d:=k) (e:=g) (k:=h) (g:=a) l t i z j (by omega) dn⟩
  exact ⟨.zxy,line_at (a:=g) (d:=h) (e:=a) (k:=d) (g:=e) l z i (by omega) j t kn⟩

lemma Eight.gaps (o : Eight 0 a x y d e k g h) (l : L.Nodup)
    (dn : d<L.length) (kn : k<L.length) (hn : h<L.length) (r) :
    coreArc L x y ⊆ gapsAt L (frameAt L r a d e k g h) ∧
    (gapsAt L (frameAt L r a d e k g h)).toFinset \ (coreArc L x y).toFinset =
      (cutFour a x y d e k g h).image (entry L) := by
  have eq : (coreArc L x y).toFinset=(band x y).image (entry L) := by
    ext;rw [List.mem_toFinset,core_mem,mem_image]
  have ad : a<d := by obtain ⟨u,v,w⟩ := o.onX;omega
  have fit : openThree a d e k g h ⊆ range L.length := by
    intro i t
    simp only [openThree,mem_union,mem_Ioo] at t
    rw [mem_range];omega
  have gg := gaps_image l r ad (show e<k from o.onY) (show g<h from o.onZ) dn kn hn
  constructor
  · intro i h
    rw [← List.mem_toFinset,gg]
    rw [← List.mem_toFinset,eq] at h
    exact image_subset_image o.core.1 h
  rw [gg,eq,sdiff_entry l fit o.core.1,o.core.2]

lemma Eight.opened (o : Eight 0 a x y d e k g h) (l : L.Nodup)
    (dn : d<L.length) (kn : k<L.length) (hn : h<L.length)
    (cl : ClearCuts L U M) (v : Licensed L U T f H)
    (p₁ : Disjoint (Icc a d) M) (p₂ : Disjoint (Icc e k) M) (p₃ : Disjoint (Icc g h) M)
    (pat : Pattern4 (UsesArrow T f) p q a x y d e k g h) (r) :
    let w := frameAt L r a d e k g h
    Exposed U w (gapAt L w.a w.d) (gapAt L w.e w.f) (gapAt L w.g w.h) := by
  obtain ⟨m₁,_,_,_,m₂,_,m₃,_⟩ := pat.ends (C:=fun i => entry L i ∉ U)
    (fun _ _ h => ⟨(v _ _ h).1,(v _ _ h).2.1⟩)
  have ad : a<d := by obtain ⟨u,v,w⟩ := o.onX;omega
  have w₁ := clear_section cl ad.le dn m₁ p₁
  have w₂ := clear_section cl (show e ≤ k from Nat.le_of_lt o.onY) kn m₂ p₂
  have w₃ := clear_section cl (show g ≤ h from Nat.le_of_lt o.onZ) hn m₃ p₃
  cases r <;> simp only [frameAt,ports,Exposed,gap_at_entry l ad dn,gap_at_entry l (show e<k from o.onY) kn,
    gap_at_entry l (show g<h from o.onZ) hn]
  · exact ⟨w₁,w₂,w₃⟩
  · exact ⟨w₂,w₃,w₁⟩
  exact ⟨w₃,w₁,w₂⟩
end CycleLengths.Shorten
