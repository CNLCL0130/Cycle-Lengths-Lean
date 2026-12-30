import CycleLengths.ChordGraph
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n x y z a b d e k g h : ℕ} {P : Segment G n}
    {T : Row} {f : ℕ → ℕ} {E F : LinksSet} {p q : Bool} {L M : List ℕ}
    {A B : Tip → Prop} {u : Tip → ℕ}

def copyArm (C : Segment (indexGraph P) x)
    (iso : ∀ i ≤ x, ∀ j ≤ x, apart (C.v i) (C.v j)=apart i j)
    (F : LinksSet) : Segment (indexGraph (basePath n F)) x where
  v := C.v
  inj := C.inj
  edge := by
    intro i hi
    apply native_adj
    change apart (C.v i) (C.v (i+1))=1
    rw [iso _ hi.le _ hi];unfold apart;omega

def Isometric.over {R : Ribbon P x y z} (w : Isometric R) (F : LinksSet) :
    Ribbon (basePath n F) x y z :=
  ⟨copyArm R.X w.1 F,copyArm R.Y w.2.1 F,copyArm R.Z w.2.2 F,R.xy,R.xz,R.yz⟩

lemma UsePass.enlarge (v : UsePass (basePath n E) p q e k g h L M) (s : E ⊆ F) :
    UsePass (basePath n F) p q e k g h L M := by
  obtain ⟨m,t,i,j,a,b,c⟩ := v
  exact ⟨m,t,i,j,chord_mono s a,⟨b.first,b.last,b.links.imp (fun _ _ z => chord_mono s z)⟩,
    chord_mono s c⟩

lemma Display.base {R : Ribbon (basePath n E) x y z}
    (w : Display R T f A B u) (v : R.Contains L) (t : R.Anchors p q e k g h) :
    ∃ J ⊆ E, #J ≤ 2 ∧ ∀ F, J ⊆ F → ∃ M, UsePass (basePath n F) p q e k g h L M := by
  obtain ⟨a,b,m,_,_⟩ := w.left.low
  obtain ⟨c,d,s,_,_⟩ := w.right.high
  obtain ⟨J,sub,bound,r⟩ := pair_extract m.2.2.2 s.2.2.2
  refine ⟨J,sub,bound,?_⟩
  intro F l
  have m' : (w.iso.over F).link a b := ⟨m.1,m.2.1,m.2.2.1,(r F l).1⟩
  have s' : (w.iso.over F).swap.link c d := ⟨s.1,s.2.1,s.2.2.1,(r F l).2⟩
  obtain ⟨_,⟨M,y,_⟩,_⟩ := (Ribbon.direct m' s').attains (by omega) v t
  exact ⟨M,y⟩

lemma default_four {R : Ribbon (basePath n E) x y z}
    (w : Display R T f A B u) (v : R.Contains L) (t : R.Anchors p q e k g h)
    (fixed : Fixed (basePath n E) p q a d e k g h) (old : F ⊆ E) :
    ∃ J ⊆ E, F ⊆ J ∧ #J ≤ #F+4 ∧ Fixed (basePath n J) p q a d e k g h ∧
      ∃ M, UsePass (basePath n J) p q e k g h L M := by
  obtain ⟨D,ds,dn,outer⟩ := fixed.extract
  obtain ⟨C,cs,cn,middle⟩ := w.base v t
  have := card_union_le F D
  have := card_union_le (F ∪ D) C
  exact ⟨_,union_subset (union_subset old ds) cs,Subset.trans subset_union_left subset_union_left,
    by omega,outer _ (Subset.trans subset_union_right subset_union_left),middle _ subset_union_right⟩
end CycleLengths.Shorten
