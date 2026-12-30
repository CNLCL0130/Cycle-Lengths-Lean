import CycleLengths.Overlay
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}

open Arrangement
variable {S D₀ Z P V W₀ : Row} {s : Stock} {r t δ u q₀ z : ℕ} {ε : ℚ}

variable {O : Row} {τ : ℕ → ℕ} {b₀ c₀ m₀ k₀ : ℕ}

lemma entry_comp (s : entry L 0=0) (i) : entry (D.map (entry L)) i=entry L (entry D i) := by
  by_cases h : i < D.length
  · exact entry_map _ h
  simp [entry,List.getElem?_eq_none (not_lt.mp h),show entry L 0=0 from s] at *
  exact s.symm

lemma Landing.trace (l : Landing n T f M P d r k₀ m L E O τ z)
    (t : Traced D (arrowsE O τ) Y h j k g) :
    Traced (D.map (entry L)) (arrowsE T f) Y h j k g := by
  have orig {x y} (e : Original D (arrowsE O τ) x y) :
      Original (D.map (entry L)) (arrowsE T f) x y := by
    refine ⟨e.1,?_⟩
    rw [entry_comp l.path.strip.start,entry_comp l.path.strip.start,← backEdge_apply]
    exact l.sub_edges (Subset.refl _) (mem_union_right _ (mem_image_of_mem _ e.2))
  have shift {X} (q : Witnesses D (arrowsE O τ) Y X) :
      Witnesses (D.map (entry L)) (arrowsE T f) Y X := by
    intro i h m
    obtain ⟨y,b,e⟩ := q _ h m
    exact ⟨_,b,orig e⟩
  obtain ⟨A,I,J,K,p,q,r,u,v⟩ := t
  refine ⟨A,I,J,K,p,q,r,u,v.nested,by rw [List.length_map];exact v.pair,
    by rw [List.length_map];exact v.single,v.unique,v.separate,v.cover,
    fun _ e => shift (v.supplied.1 _ e),?_⟩
  intro i hi
  obtain ⟨b,x,c,y,d,e⟩ := v.supplied.2 _ hi
  exact ⟨shift b,_,c,_,d,orig e⟩

variable {α : Type*} {Γ : SimpleGraph α} {Q : Segment Γ n}

lemma original_adj (wire : Wired Q T f) (u : Reroute Q D) (e : Original D (arrowsE T f) x y) :
    Γ.Adj (u.path.v x) (u.path.v y) := by
  obtain ⟨i,h,m⟩ := mem_image.mp e.2
  change Γ.Adj (Q.v (entry D x)) (Q.v (entry D y))
  rcases edge_eq.mp m.symm with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact wire _ h
  exact (wire _ h).symm

lemma traced_real (w : Traced D (arrowsE T f) Y h j k g)
    (wire : Wired Q T f) (u : Reroute Q D) : Excluding u.path Y h j k g := by
  have showSupport {X} (q : Witnesses D (arrowsE T f) Y X) : Supports u.path Y X := by
    intro i h m
    obtain ⟨y,b,e⟩ := q _ h m
    exact ⟨_,b,e.1,original_adj wire u e⟩
  obtain ⟨A,I,J,K,p,q,r,l,v⟩ := w
  refine ⟨A,I,J,K,p,q,r,l,v.nested,?_,?_,v.unique,v.separate,v.cover⟩
  · intro i h
    obtain ⟨a,b,c,d⟩ := v.pair _ h
    obtain ⟨s,x,e,y,t,o⟩ := v.supplied.2 _ h
    exact ⟨a,b,c,d,showSupport s,_,e,_,t,original_adj wire u o⟩
  intro x h
  exact ⟨(v.single _ h).1,(v.single _ h).2,showSupport (v.supplied.1 _ h)⟩

theorem savings_real (w : Wired Q T f) : (basePath n (arrowsE T f)).savings ⊆ Q.savings := by
  classical
  intro x hx
  obtain ⟨_,k,e,u,h,a,t⟩ := mem_filter.mp hx
  have v : Reroute (basePath n (arrowsE T f)) u.support := by
    refine ⟨⟨?_,?_,u.chain'_adj_support⟩,h.support_nodup,?_⟩
    · rw [List.head?_eq_head (by simp),u.head_support];rfl
    · rw [List.getLast?_eq_getLast (by simp),u.getLast_support];rfl
    intro i hi
    obtain ⟨j,hj,_,eq⟩ := t _ hi
    exact (show j=i from eq) ▸ hj
  have c := v.size
  rw [Walk.length_support] at c
  rw [← show #(dropped n u.support)=x by omega]; exact (v.real w).attainable
end CycleLengths.Shorten
