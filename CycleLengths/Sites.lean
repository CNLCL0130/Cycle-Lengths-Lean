import CycleLengths.BoxLinks
namespace CycleLengths.Shorten
open Finset Mesh
abbrev Tip := ℕ × Bool
variable {T S M U W D : Row} {f g : ℕ → ℕ} {n r a b : ℕ} {i j : Tip}

def symb (T : Row) (f : ℕ → ℕ) (i : Tip) := endpoint (lowEnd T f) (highEnd T f) i
def site (T : Row) (f : ℕ → ℕ) (i : Tip) :=
  if i.2=tailSide T f i.1 then i.1 else f i.1

lemma site_chosen (T f x) : site T f (x,tailSide T f x)=x := by simp [site]
lemma site_edge (T f i) : edge (site T f i) (site T f (opposite i))=arrow f i.1 := by
  obtain ⟨x,b⟩ := i
  cases e : tailSide T f x <;> cases b <;> simp [site,opposite,arrow,e,edge_symm]

lemma site_cases (T f i) :
    (site T f i=i.1 ∧ symb T f i=location T f i.1) ∨
    (site T f i=f i.1 ∧ symb T f i=onHead T f i.1) := by
  obtain ⟨x,b⟩ := i
  by_cases h : onHead T f x < location T f x <;> cases b <;>
    simp [site,symb,endpoint,lowEnd,highEnd,tailSide,h] <;> omega

lemma Arrows.site_lt (h : Arrows n T f) (m : i.1 ∈ T) : site T f i<n := by
  have := h.fit _ m
  have := mem_range.mp (h.sub m)
  unfold site;split <;> assumption

lemma site_range (h : i.1 ∈ T) (f) :
    location T f (site T f i) ≤ symb T f i ∧ symb T f i<location T f (site T f i+1) := by
  rcases site_cases T f i with ⟨x,y⟩|⟨x,y⟩
  · rw [x,y];exact ⟨le_rfl,loc_mono _ _ (Nat.lt_succ_self _)⟩
  rw [x,y];exact ⟨(head_pos h).1.le,(head_pos h).2⟩

lemma margins.tip (h : margins S (lowEnd T f) (highEnd T f) D r) (m : i.1 ∈ S) :
    symb T f i ∉ strips D r := by
  have z := h _ m
  unfold symb endpoint;split <;> tauto

lemma site_level (m : i.1 ∈ T) (cap : ∀ x, #(heads T f {x}) ≤ r)
    (ok : symb T f i ∉ strips D r) :
    level D (location T f (site T f i))=level D (symb T f i) := by
  have v := site_range m f
  refine (level_mono _ v.1).eq_or_lt.resolve_right ?_
  intro h
  obtain ⟨t,ht,a,b⟩ := level_lt.mp h
  apply ok
  rw [head_step] at v
  have := cap (site T f i)
  exact mem_biUnion.mpr ⟨_,ht,disk_mem.mpr (by omega)⟩

def excluded (T : Row) (f : ℕ → ℕ) (U : Row) :=
  U.image (location T f) ∪ (heads T f U).image (onHead T f)

lemma excluded_size (T f U) : #(excluded T f U) ≤ width T f U :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma excluded_site (m : i.1 ∈ T) (ok : symb T f i ∉ excluded T f U) : site T f i ∉ U := by
  intro h
  apply ok
  rcases site_cases T f i with ⟨x,y⟩|⟨x,y⟩
  · rw [x] at h;rw [y];exact mem_union_left _ (mem_image_of_mem _ h)
  rw [x] at h;rw [y]
  exact mem_union_right _ (mem_image_of_mem _ (show i.1 ∈ heads T f U from mem_filter.mpr ⟨m,h⟩))

lemma cleanEnds.tip {E : Row}
    (h : cleanEnds S (lowEnd T f) (highEnd T f) W M E) (m : i.1 ∈ S) :
    symb T f i ∉ E ∧ level W (symb T f i) ∉ M.image (level W) := by
  have z := h _ m
  unfold symb endpoint;split <;> tauto

structure Prepared (n r : ℕ) (T : Row) (f : ℕ → ℕ) (M U S W D : Row) : Prop where
  arrows : Arrows n T f
  cap : ∀ x, #(heads T f {x}) ≤ r
  sub : S ⊆ T
  safe : cleanEnds S (lowEnd T f) (highEnd T f) W (M.image (location T f)) (excluded T f U)
  clear : margins S (lowEnd T f) (highEnd T f) D r

lemma Prepared.ends (h : Prepared n r T f M U S W D) (m : i.1 ∈ S) :
    site T f i<n ∧ symb T f i<2*n ∧ location T f (site T f i)<2*n ∧
    level D (location T f (site T f i))=level D (symb T f i) := by
  have x := h.arrows.site_lt (i:=i) (h.sub m)
  have y := h.arrows.limit
  exact ⟨x,(site_range (i:=i) (h.sub m) f).2.trans_le (((loc_mono _ _).monotone x).trans y),
    (loc_mono _ _ x).trans_le y,site_level (h.sub m) h.cap (h.clear.tip m)⟩

lemma Prepared.ordered (h : Prepared n r T f M U S W D) (p : i.1 ∈ S) (q : j.1 ∈ S)
    (l : level D (symb T f i)<level D (symb T f j)) : site T f i<site T f j := by
  rw [← (h.ends p).2.2.2,← (h.ends q).2.2.2] at l
  exact lt_of_not_ge (fun e => not_le.mpr l (level_mono _ ((loc_mono _ _).monotone e)))
end CycleLengths.Shorten
