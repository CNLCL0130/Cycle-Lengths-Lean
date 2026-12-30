import CycleLengths.Baseline
namespace CycleLengths.Shorten
open Finset Mesh
variable {n x y a b c d e f g h i : ℕ} {P : ℕ → ℕ → Prop}
    {L M A B C D I J K : List ℕ} {r : Phase} {p q : Bool} {U W : Row} {l : Ports}

def missingEdge (x y : ℕ) (L : List ℕ) :=
  List.Chain' (fun i j => edge i j ≠ edge x y) L

lemma miss_iff (v : L.Nodup) (mx : x ∈ L) (my : y ∈ L) :
    missingEdge x y L ↔ apart (pos L x) (pos L y) ≠ 1 := by
  have bound := pos_lt mx
  have bound' := pos_lt my
  rw [missingEdge,List.chain'_iff_get,apart]
  simp only [List.get_eq_getElem]
  constructor
  · intro s e
    have step (i) (h : i < L.length-1) : edge (entry L i) (entry L (i+1)) ≠ edge x y := by
      rw [entry_eq (by omega : i < L.length),entry_eq (by omega : i+1 < L.length)]
      exact s _ h
    rcases (show pos L x+1=pos L y ∨ pos L y+1=pos L x by omega) with m|m
    · have z := step (pos L x) (by omega)
      rw [m,read_pos mx,read_pos my] at z;exact z rfl
    have z := step (pos L y) (by omega)
    rw [m,read_pos mx,read_pos my] at z;exact z (edge_symm _ _)
  intro s i hi eq
  have a : pos L (L[i])=i := List.idxOf_getElem v _ _
  have b : pos L (L[i+1])=i+1 := List.idxOf_getElem v _ _
  rcases edge_eq.mp eq with ⟨u,t⟩|⟨u,t⟩ <;> rw [u] at a <;> rw [t] at b <;> omega

lemma missingEdge.reverse (h : missingEdge x y L.reverse) : missingEdge x y L := by
  exact (List.chain'_reverse.mp h).imp fun i j e => by rw [edge_symm];exact e

lemma without_twist (v : missingEdge x y (twist r p q A B C D M)) :
    missingEdge x y A ∧ missingEdge x y B ∧ missingEdge x y C ∧ missingEdge x y D := by
  cases r <;> cases p <;> cases q <;>
    simp only [twist,missingEdge,List.chain'_append] at v <;>
    rcases v with ⟨⟨⟨⟨u,t,_⟩,s,_⟩,k,_⟩,l,_⟩ <;>
    refine ⟨u,?_,?_,l⟩ <;> first | assumption | apply missingEdge.reverse;assumption

lemma miss_insert (p : missingEdge x y A) (q : missingEdge x y B)
    (ha : A.getLast?=some a) (hb : B.head?=some b)
    (s : inside W (a::I++[b])) (xw : x ∉ W) (yw : y ∉ W) :
    missingEdge x y (A++I++B) := by
  have no (u) (v) (t : u ∈ W) : edge u v ≠ edge x y := by
    intro e
    rcases edge_eq.mp e with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact xw t
    exact yw t
  have sub : inside W I := fun u e => s _ (by simp [e])
  have z : missingEdge x y I := by
    apply List.chain'_iff_get.mpr
    intro i hi
    exact no _ _ (sub _ (List.get_mem _ _))
  have both : missingEdge x y (A++I) := by
    apply List.Chain'.append p z
    intro i hi j _
    simp only [ha,Option.mem_def,Option.some.injEq] at hi
    subst i;exact no _ _ (s _ (by simp))
  apply List.Chain'.append both q
  intro i _ j hj
  simp only [hb,Option.mem_def,Option.some.injEq] at hj
  subst j;rw [edge_symm];exact no _ _ (s _ (by simp))

def Concealed (W : Row) (l : Ports) (I J K : List ℕ) :=
  inside W (l.a::I++[l.d]) ∧ inside W (l.e::J++[l.f]) ∧ inside W (l.g::K++[l.h])

lemma Concealed.middle (h : Concealed W l I J K) : inside W (I++J++K) := by
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with (h'|h')|h'
  · exact h.1 _ (by simp [h'])
  · exact h.2.1 _ (by simp [h'])
  exact h.2.2 _ (by simp [h'])

lemma Concealed.restore (w : Concealed W l I J K) (v : Faces l A B C D)
    (a : missingEdge x y A) (b : missingEdge x y B)
    (c : missingEdge x y C) (d : missingEdge x y D) (xw : x ∉ W) (yw : y ∉ W) :
    missingEdge x y (parts A I B J C K D) := by
  have k := miss_insert a b v.a v.d w.1 xw yw
  have t := miss_insert k c (by rw [List.getLast?_append,v.e];rfl) v.f w.2.1 xw yw
  exact miss_insert t d (by rw [List.getLast?_append,v.g];rfl) v.h w.2.2 xw yw

theorem Intact.retain (o : Intact n U (parts A I B J C K D)) (s : U ⊆ W)
    (v : Faces l A B C D) (w : Concealed W l I J K)
    (m : (parts A I B J C K D).Nodup) (u : (twist r p q A B C D M).Nodup) :
    Intact n W (twist r p q A B C D M) := by
  have keep (x) (hx : x ∉ W) : x ∉ U := fun h => hx (s h)
  have mem (x) (h : x<n) (hx : x ∉ W) : x ∈ twist r p q A B C D M := by
    have z := o.mem x h (keep _ hx)
    rw [(parts_perm _ _ _ _ _ _ _).mem_iff,List.mem_append] at z
    rw [(twist_perm _ _ _ _ _ _ _ _).mem_iff,List.mem_append]
    exact .inl (z.resolve_right (fun k => hx (w.middle _ k)))
  refine ⟨mem,?_⟩
  intro x h hx hy
  by_contra fail
  obtain ⟨a,b,c,d⟩ := without_twist ((miss_iff u (mem x (by omega) hx) (mem _ h hy)).mpr fail)
  exact ((miss_iff m (o.mem x (by omega) (keep _ hx)) (o.mem _ h (keep _ hy))).mp
    (w.restore v a b c d hx hy)) (o.step _ h (keep _ hx) (keep _ hy))
end CycleLengths.Shorten
