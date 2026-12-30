import CycleLengths.Sites
namespace CycleLengths.Shorten
open Finset Mesh
variable {T S M U W D B C : Row} {f g : ℕ → ℕ} {n r w a b c : ℕ} {i j : Tip}

def Solid (B : Row) := ∀ x ∈ B, ∀ y ∈ B, Icc x y ⊆ B

def Guard (M U : Row) := ∀ B, Solid B → Disjoint B M → ∀ x ∈ B, x ∉ U → Disjoint B U

structure Window (n w : ℕ) (T : Row) (f : ℕ → ℕ) (M U B : Row) : Prop where
  fit : B ⊆ range n
  solid : Solid B
  free : Disjoint B M
  fresh : Disjoint B U
  size : width T f B ≤ w

lemma width_mono (T f) (s : B ⊆ C) : width T f B ≤ width T f C := by
  apply Nat.add_le_add (card_le_card s)
  exact card_le_card (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,s (mem_filter.mp h).2⟩)

lemma width_union (T f B C) : width T f (B ∪ C) ≤ width T f B + width T f C := by
  have e : heads T f (B ∪ C)=heads T f B ∪ heads T f C := by
    ext; simp only [heads,mem_filter,mem_union,and_or_left]
  have := card_union_le B C
  have := card_union_le (heads T f B) (heads T f C)
  unfold width;rw [e];omega

lemma Window.cut (v : Window n w T f M U B) (s : C ⊆ B) (t : Solid C) :
    Window n w T f M U C := ⟨Subset.trans s v.fit,t,v.free.mono_left s,v.fresh.mono_left s,
    (width_mono _ _ s).trans v.size⟩

def region (n : ℕ) (T : Row) (f g : ℕ → ℕ) (a : ℕ) :=
  (range n).filter fun x => g (location T f x)=a

lemma mem_region : b ∈ region n T f g a ↔ b<n ∧ g (location T f b)=a := by
  simp [region]

lemma region_dis (n T f g) (e : a ≠ b) :
    Disjoint (region n T f g a) (region n T f g b) := by
  exact disjoint_left.mpr fun _ x y => e ((mem_region.mp x).2.symm.trans (mem_region.mp y).2)

lemma region_solid (n T f a) (mg : Monotone g) : Solid (region n T f g a) := by
  intro x hx y hy z hz
  obtain ⟨_,u⟩ := mem_region.mp hx
  obtain ⟨l,v⟩ := mem_region.mp hy
  obtain ⟨p,q⟩ := mem_Icc.mp hz
  exact mem_region.mpr ⟨q.trans_lt l,le_antisymm ((mg ((loc_mono _ _).monotone q)).trans_eq v)
    (u.symm.trans_le (mg ((loc_mono _ _).monotone p)))⟩

lemma width_small (cap : ∀ x, #(heads T f {x}) ≤ r) (ne : B.Nonempty)
    (small : ∀ x ∈ B, ∀ y ∈ B, location T f y<location T f x+w) :
    width T f B ≤ w+r := by
  let x := B.min' ne
  let y := B.max' ne
  have m := B.min'_mem ne
  have u := B.max'_mem ne
  have l : x ≤ y := B.min'_le _ u
  have v := small x m y u
  have t := exact_width T f (show x ≤ y+1 by omega)
  rw [head_step] at t
  have := cap y
  have s : B ⊆ Ico x (y+1) := fun _ h => mem_Ico.mpr ⟨B.min'_le _ h,Nat.lt_succ_of_le (B.le_max' _ h)⟩
  exact (width_mono T f s).trans (by omega)

lemma Prepared.member (h : Prepared n r T f M U S W D) (z : Zones (2*n) W D g)
    (m : i.1 ∈ S) (e : g (symb T f i)=a) : site T f i ∈ region n T f g a := by
  obtain ⟨u,v,t,l⟩ := h.ends m
  exact mem_region.mpr ⟨u,(z.whole _ t _ v l).trans e⟩

theorem Prepared.window (h : Prepared n r T f M U S W D) (z : Zones (2*n) W D g)
    (cut : Narrow (2*n) W w) (guard : Guard M U)
    (m : i.1 ∈ S) (e : g (symb T f i)=a) :
    Window n (w+r) T f M U (region n T f g a) := by
  have s := h.member z m e
  have solid := region_solid n T f a z.mono
  have p := h.safe.tip (i:=i) m
  have fit (x) (hx : x ∈ region n T f g a) : location T f x<2*n :=
    (loc_mono _ _ (mem_region.mp hx).1).trans_le h.arrows.limit
  have free : Disjoint (region n T f g a) M := by
    apply disjoint_left.mpr
    intro x hx hy
    apply p.2
    exact mem_image.mpr ⟨_,mem_image_of_mem _ hy,z.within _ (fit _ hx) _ (h.ends (i:=i) m).2.1
      ((mem_region.mp hx).2.trans e.symm)⟩
  refine ⟨filter_subset _ _,solid,free,guard _ solid free _ s (excluded_site (h.sub m) p.1),?_⟩
  apply width_small h.cap ⟨_,s⟩
  intro x hx y hy
  exact cut _ (fit _ hx) _ (fit _ hy) (z.within _ (fit _ hx) _ (fit _ hy)
    ((mem_region.mp hx).2.trans (mem_region.mp hy).2.symm))
end CycleLengths.Shorten
