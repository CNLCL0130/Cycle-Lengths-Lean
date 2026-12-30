import CycleLengths.Variation
namespace CycleLengths.Shorten
open Finset Mesh SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {P : Segment G n} {a d e f g h : ℕ}
  {A B C D M A' B' C' D' M' : List ℕ} {p q : Bool} {U : Row}

inductive Phase
  | xyz
  | yzx
  | zxy

variable {r : Phase}

structure Ports where
  a : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ

def ports (r : Phase) (a d e f g h : ℕ) : Ports :=
  match r with
  | .xyz => ⟨a,d,e,f,g,h⟩
  | .yzx => ⟨e,f,g,h,a,d⟩
  | .zxy => ⟨g,h,a,d,e,f⟩

structure Exterior (P : Segment G n) (l : Ports) (A B C D : List ℕ) : Prop where
  pre : Strip P 0 l.a A
  one : Strip P l.d l.e B
  two : Strip P l.f l.g C
  post : Strip P l.h n D

def twist (r : Phase) (p q : Bool) (A B C D M : List ℕ) :=
  match r,p,q with
  | .xyz,false,false => A++C++B++M++D
  | .xyz,false,true => A++C++M.reverse++B.reverse++D
  | .xyz,true,false => A++B.reverse++C.reverse++M++D
  | .xyz,true,true => A++C.reverse++B++M++D
  | .yzx,false,false => A++M++C++B++D
  | .yzx,false,true => A++M++B.reverse++C.reverse++D
  | .yzx,true,false => A++C.reverse++M.reverse++B++D
  | .yzx,true,true => A++M++C++B.reverse++D
  | .zxy,false,false => A++C++M++B++D
  | .zxy,false,true => A++M.reverse++C.reverse++B++D
  | .zxy,true,false => A++C++B.reverse++M.reverse++D
  | .zxy,true,true => A++B.reverse++M.reverse++C.reverse++D

theorem twist_connect (w : Exterior P (ports r a d e f g h) A B C D)
    (z : Fixed P p q a d e f g h)
    (m : Pass P (middleY p q e f) (middleZ p q g h) M) :
    Strip P 0 n (twist r p q A B C D M) := by
  obtain ⟨ha,hb,hc,hd⟩ := w
  cases r <;> cases p <;> cases q <;> simp only [ports,Fixed,middleY,middleZ,Bool.not_false,
    Bool.not_true,Bool.true_and,Bool.false_and,Bool.false_eq_true,if_false,if_true] at ha hb hc hd z m
  · exact (((ha.connect z.1 hc).connect z.2.symm hb).insertPass m hd)
  · exact (((ha.connect z.1 hc).insertPass m.rev hb.rev).connect z.2 hd)
  · exact (((ha.connect z.1 hb.rev).connect z.2 hc.rev).insertPass m hd)
  · exact (((ha.connect z.1 hc.rev).connect z.2.symm hb).insertPass m hd)
  · exact (((ha.insertPass m hc).connect z.1 hb).connect z.2.symm hd)
  · exact (((ha.insertPass m hb.rev).connect z.1.symm hc.rev).connect z.2.symm hd)
  · exact (((ha.connect z.1.symm hc.rev).insertPass m.rev hb).connect z.2.symm hd)
  · exact (((ha.insertPass m hc).connect z.1 hb.rev).connect z.2.symm hd)
  · exact (((ha.connect z.2.symm hc).insertPass m hb).connect z.1 hd)
  · exact (((ha.insertPass m.rev hc.rev).connect z.2 hb).connect z.1 hd)
  · exact (((ha.connect z.2.symm hc).connect z.1.symm hb.rev).insertPass m.rev hd)
  · exact (((ha.connect z.1.symm hb.rev).insertPass m.rev hc.rev).connect z.2 hd)

lemma twist_perm (r p q A B C D M) :
    (twist r p q A B C D M).Perm (A++B++C++D++M) := by
  apply Multiset.coe_eq_coe.mp
  cases r <;> cases p <;> cases q <;>
    simp only [twist,← Multiset.coe_add,Multiset.coe_reverse] <;>
    simp only [add_assoc,add_comm,add_left_comm]

lemma Vary.twist (u : Vary U A A') (v : Vary U B B') (w : Vary U C C') (t : Vary U D D')
    (m : Vary U M M') (r p q) :
    Vary U (twist r p q A B C D M) (twist r p q A' B' C' D' M') := by
  cases r <;> cases p <;> cases q
  · exact ((((u.join w).join v).join m).join t)
  · exact ((((u.join w).join m.rev).join v.rev).join t)
  · exact ((((u.join v.rev).join w.rev).join m).join t)
  · exact ((((u.join w.rev).join v).join m).join t)
  · exact ((((u.join m).join w).join v).join t)
  · exact ((((u.join m).join v.rev).join w.rev).join t)
  · exact ((((u.join w.rev).join m.rev).join v).join t)
  · exact ((((u.join m).join w).join v.rev).join t)
  · exact ((((u.join w).join m).join v).join t)
  · exact ((((u.join m.rev).join w.rev).join v).join t)
  · exact ((((u.join w).join v.rev).join m.rev).join t)
  · exact ((((u.join v.rev).join m.rev).join w.rev).join t)
end CycleLengths.Shorten
