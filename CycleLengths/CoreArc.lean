import CycleLengths.ReplayParts
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {n x y a b c d e k g h i j m : ℕ} {p q : Bool} {phase : Phase}
  {L N L' N' A B C D I J K W : List ℕ} {E F H : LinksSet} {T M U X Y R : Row} {f : ℕ → ℕ}


def coreArc (L : List ℕ) (x y : ℕ) :=
  if x ≤ y then sectionAt L x (y+1) else (sectionAt L y (x+1)).reverse

lemma core_mem : i ∈ coreArc L x y ↔ ∃ j ∈ band x y, entry L j=i := by
  unfold coreArc
  split
  next h =>
    simp only [section_mem,band_oriented h,mem_Icc,Nat.lt_succ_iff,and_assoc]
  next h =>
    rw [List.mem_reverse,band_symm]
    simp only [section_mem,band_oriented (le_of_not_ge h),mem_Icc,Nat.lt_succ_iff,and_assoc]

lemma core_strip (w : Reroute (basePath n E) L) (u : x<L.length) (v : y<L.length) :
    Strip (basePath n E) (entry L x) (entry L y) (coreArc L x y) := by
  unfold coreArc
  split
  next h => exact Arrangement.section_strip w h v
  next h => exact (Arrangement.section_strip w (le_of_not_ge h) u).rev

lemma core_simple (w : L.Nodup) (u : x<L.length) (v : y<L.length) : (coreArc L x y).Nodup := by
  have p (a b) (l : a ≤ b) (h : b<L.length) : (sectionAt L a (b+1)).Nodup := by
    have e : sectionAt L 0 a++sectionAt L a (b+1)++sectionAt L (b+1) L.length=L := by
      rw [section_join _ (Nat.zero_le _) (by omega),section_join _ (Nat.zero_le _) h,section_all]
    rw [← e] at w
    exact (List.nodup_append.mp (List.nodup_append.mp w).1).2.1
  unfold coreArc
  split
  next l => exact p _ _ l v
  next l => exact (List.reverse_perm _).nodup_iff.mpr (p _ _ (le_of_not_ge l) u)

abbrev frameAt (L : List ℕ) (r : Phase) (a d e k g h : ℕ) :=
  ports r (entry L a) (entry L d) (entry L e) (entry L k) (entry L g) (entry L h)

lemma gap_at_entry (w : L.Nodup) (l : a<b) (u : b<L.length) :
    gapAt L (entry L a) (entry L b)=sectionAt L (a+1) b := by
  rw [gapAt,pos_entry w (l.trans u),pos_entry w u]

lemma gap_image (w : L.Nodup) (l : a<b) (u : b<L.length) :
    (gapAt L (entry L a) (entry L b)).toFinset=(Ioo a b).image (entry L) := by
  rw [gap_at_entry w l u,sectionToFinset]

def openThree (a d e k g h : ℕ) := Ioo a d ∪ Ioo e k ∪ Ioo g h

lemma gaps_image (w : L.Nodup) (r) (ad : a<d) (ek : e<k) (gh : g<h)
    (dn : d<L.length) (kn : k<L.length) (hn : h<L.length) :
    (gapsAt L (frameAt L r a d e k g h)).toFinset=(openThree a d e k g h).image (entry L) := by
  unfold openThree
  rw [image_union,image_union,← gap_image w ad dn,← gap_image w ek kn,← gap_image w gh hn]
  ext i
  simp only [frameAt,List.mem_toFinset,rotated_gaps,mem_union,or_assoc]

lemma Eight.core (o : Eight 0 a x y d e k g h) :
    band x y ⊆ openThree a d e k g h ∧
      openThree a d e k g h \ band x y=cutFour a x y d e k g h := by
  obtain ⟨⟨p,q,r⟩,l,t,z⟩ := o
  constructor
  · intro i hi
    rw [band_mem] at hi
    exact mem_union_left _ (mem_union_left _ (mem_Ioo.mpr (by omega)))
  ext i
  simp only [openThree,mem_sdiff,cutFour,band_mem,mem_union,mem_Ioo]
  unfold Cyclic3 at z
  omega

lemma sdiff_entry (w : L.Nodup) (l : X ⊆ range L.length) (z : Y ⊆ X) :
    X.image (entry L) \ Y.image (entry L)=(X \ Y).image (entry L) := by
  ext i
  constructor
  · intro h
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hj,fun k => n (mem_image_of_mem _ k)⟩)
  intro h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  obtain ⟨p,q⟩ := mem_sdiff.mp hj
  refine mem_sdiff.mpr ⟨mem_image_of_mem _ p,?_⟩
  intro m
  obtain ⟨k,hk,r⟩ := mem_image.mp m
  have t := congrArg (pos L) r
  rw [pos_entry w (mem_range.mp (l (z hk))),pos_entry w (mem_range.mp (l p))] at t
  exact q (t ▸ hk)
end CycleLengths.Shorten
