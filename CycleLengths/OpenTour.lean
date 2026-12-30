import CycleLengths.Circuit
namespace CycleLengths.Example
open Finset SimpleGraph
variable {n a b i j k l x y z m s r p u : ℕ} {f h : ℕ → ℕ} {R : ℕ → ℕ → Prop}
  {G : SimpleGraph (Fin (n+1))} {C : RingOrder G l}

structure Tour (n l : ℕ) (f : ℕ → ℕ) : Prop where
  pos : 3 ≤ l
  fit : ∀ i, f i ≤ n
  inj : ∀ i j, i<l → j<l → f i=f j → i=j

def StepsIn (R : ℕ → ℕ → Prop) (f : ℕ → ℕ) (l : ℕ) :=
  ∀ i<l, link R (f i) (f (i+1))

def circuit (C : RingOrder G l) (p : ℕ) (i : ℕ) := (C.atP p i).val

lemma tour (C : RingOrder G l) (a : p<l) : Tour n l (circuit C p) :=
  ⟨C.pos,fun i => Nat.le_of_lt_succ (C.atP p i).isLt,
    fun _ _ h u e => C.distinct a h u (Fin.ext e)⟩

lemma Tour.distinct (v : Tour n l f) (a : across n (f 0) (f (l-1))) (b : i<l-1) :
    ¬across n (f i) (f (i+1)) := by
  have p := v.pos
  intro x
  have s : f i=f 0 ∧ f (i+1)=f (l-1) ∨ f (i+1)=f 0 ∧ f i=f (l-1) := by
    unfold across at *;omega
  rcases s with ⟨e,g⟩|⟨e,g⟩
  · have := v.inj _ _ (by omega) (by omega) e
    have := v.inj _ _ (by omega) (by omega) g
    omega
  have := v.inj _ _ (by omega) (by omega) e
  omega

lemma tour_split (C : RingOrder (graph n R) l) :
    ∃ f, Tour n l f ∧ ((StepsIn R f l ∧ f 0=f l) ∨
      (StepsIn R f (l-1) ∧ across n (f 0) (f (l-1)))) := by
  have pos := C.pos
  by_cases u : StepsIn R (circuit C 0) l
  · exact ⟨_,tour C (by omega : 0<l),.inl ⟨u,congrArg Fin.val (C.periodic 0)⟩⟩
  unfold StepsIn at u
  push_neg at u
  obtain ⟨i,a,b⟩ := u
  have c : across n (circuit C 0 i) (circuit C 0 (i+1)) := (C.along 0 i).2.resolve_left b
  let p := (i+1)%l
  have w := tour C (Nat.mod_lt (i+1) (by omega : 0<l))
  have ends : across n (circuit C p 0) (circuit C p (l-1)) := by
    have x : rot l p 0=rot l 0 (i+1) := by simp [rot,p]
    have y : rot l p (l-1)=rot l 0 i := by
      rw [rot,rot,zero_add,show p=(i+1)%l by rfl,Nat.mod_add_mod,
        show i+1+(l-1)=i+l by omega,Nat.add_mod_right]
    simp only [circuit,RingOrder.atP,x,y]
    exact c.symm
  refine ⟨_,w,.inr ⟨?_,ends⟩⟩
  intro j h
  exact (C.along p j).2.resolve_right (w.distinct ends h)
end CycleLengths.Example
