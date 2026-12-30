import CycleLengths.PortChoice
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {P : Segment G n}
    {T X Y Z : Row} {f : ℕ → ℕ} {L : List ℕ} {A B : Tip → Prop}

lemma four_tips {u t : Tip × Tip} (w : Wired P T f)
    (h : fitsPair (wire T f X Y) (wire T f X Z) u)
    (k : fitsPair (wire T f X Y) (wire T f X Z) t) (p q : Bool) :
    Fixed P p q (earlyAt (p && q) (site T f u.2) (site T f u.1))
      (earlyAt (p && q) (site T f t.1) (site T f t.2))
      (earlyAt p (dest T f u.1) (dest T f t.1)) (earlyAt p (dest T f t.1) (dest T f u.1))
      (earlyAt q (dest T f u.2) (dest T f t.2)) (earlyAt q (dest T f t.2) (dest T f u.2)) := by
  have l := w.adj (i:=u.1) h.1.1
  have r := w.adj (i:=u.2) h.2.1
  have i := w.adj (i:=t.1) k.1.1
  have j := w.adj (i:=t.2) k.2.1
  cases p <;> cases q <;> simp only [Fixed,earlyAt,Bool.true_and,Bool.false_and,
    Bool.false_eq_true,if_false,if_true] <;> exact ⟨by assumption,by assumption⟩

theorem Pattern.select (w : Wired P T f)
    (pat : Pattern (wire T f X Y) (wire T f X Z) A B (pos L ∘ site T f) (pos L ∘ dest T f)) :
    ∃ p q a d e k g h, Selected P T f L X Y Z A B p q a d e k g h := by
  obtain ⟨⟨i,ai⟩,⟨j,bj⟩,m,k,⟨p,q⟩,u,v,s,t,hu,hv,hs,ht,l,r,z⟩ := pat
  let a := earlyAt (p && q) (site T f u.2) (site T f u.1)
  let d := earlyAt (p && q) (site T f t.1) (site T f t.2)
  have la : pos L a ≤ max (pos L (site T f u.1)) (pos L (site T f u.2)) := by
    unfold a earlyAt;split <;> omega
  have rd : min (pos L (site T f t.1)) (pos L (site T f t.2)) ≤ pos L d := by
    unfold d earlyAt;split <;> omega
  obtain ⟨y,b⟩ := Pattern.flanks ai bj m hu.1 hv.1 hs.1 ht.1 l r z la rd
  have e : pos L a < pos L d := (b.core i ai).2.1.trans (b.core i ai).2.2.1
  have x : inOrder L X a d := ⟨earlyAt.mem hu.2.2.1 hu.1.2.1,earlyAt.mem ht.1.2.1 ht.2.2.1,e⟩
  have z' (j') (hj : B j') (i') (hi : A i') := And.intro (z _ hi _ hj).1.swap (z _ hi _ hj).2.swap
  have la' : pos L a ≤ max (pos L (site T f u.swap.1)) (pos L (site T f u.swap.2)) := by
    simpa only [Prod.fst_swap,Prod.snd_swap,max_comm] using la
  have rd' : min (pos L (site T f t.swap.1)) (pos L (site T f t.swap.2)) ≤ pos L d := by
    simpa only [Prod.fst_swap,Prod.snd_swap,min_comm] using rd
  obtain ⟨t',c⟩ := Pattern.flanks (u:=u.swap) (v:=v.swap) (s:=s.swap) (t:=t.swap) bj ai k
    hu.2 hv.2 hs.2 ht.2 l.swap r.swap z' la' rd'
  exact ⟨_,_,_,_,_,_,_,_,x,y,t',four_tips w hu ht p q,b,c⟩
end CycleLengths.Shorten
