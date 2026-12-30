import CycleLengths.Cover
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

open SimpleGraph Finset
namespace CycleLengths
variable {V : Type*} {G : SimpleGraph V} {n : ℕ}
def HasLength (G : SimpleGraph V) (k : ℕ) := ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = k

noncomputable def spectrum (G : SimpleGraph V) [Fintype V] : Finset ℕ := by
  classical
  exact (range (Fintype.card V+1)).filter (HasLength G)

lemma mem_spectrum [Fintype V] {k : ℕ} : k ∈ spectrum G ↔ HasLength G k := by
  classical
  unfold spectrum
  rw [mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨x,p,hp,rfl⟩
  have h := card_le_univ p.support.tail.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup,List.length_tail,Walk.length_support] at h
  rw [mem_range]
  omega

lemma close {a b : V} {p : G.Walk a b} (h : p.IsPath) (e : G.Adj a b) (len : 2 ≤ p.length) :
    HasLength G (p.length+1) := by
  refine ⟨b,p.cons e.symm,(Walk.cons_isCycle_iff _ _).mpr ⟨h,?_⟩,rfl⟩
  cases p with
  | nil => simp at len
  | @cons x y z f q =>
    rw [Walk.edges_cons,List.mem_cons]
    intro t
    obtain ⟨hq,hx⟩ := (Walk.cons_isPath_iff _ _).mp h
    rcases t with eq|mem
    · rcases Sym2.eq_iff.mp eq with ⟨bad,_⟩|⟨rfl,_⟩
      · exact e.ne bad.symm
      rw [Walk.isPath_iff_eq_nil] at hq
      subst q
      simp at len
    exact hx (q.snd_mem_support_of_mem_edges mem)

/-- A directed path on positions, where a forward edge may be a chord. -/
inductive Route (G : SimpleGraph V) (v : ℕ → V) : ℕ → ℕ → ℕ → Prop
  | nil (a : ℕ) : Route G v a a 0
  | step {a b c k} : a < b → G.Adj (v a) (v b) → Route G v b c k → Route G v a c (k+1)

namespace Route
variable {v : ℕ → V} {a b c k m : ℕ}

lemma bounds (q : Route G v a b k) : a+k ≤ b := by
  induction q with
  | nil => omega
  | step _ _ _ ih => omega

lemma append (p : Route G v a b k) (q : Route G v b c m) : Route G v a c (k+m) := by
  induction p with
  | nil => simpa
  | step h e _ ih =>
    rw [Nat.succ_add]
    exact .step h e (ih q)

lemma straight (hab : a ≤ b) (adj : ∀ i, a ≤ i → i < b → G.Adj (v i) (v (i+1))) :
    Route G v a b (b-a) := by
  induction b,hab using Nat.le_induction with
  | base => rw [Nat.sub_self]; exact .nil _
  | succ b hb ih =>
    rw [Nat.succ_sub hb]
    exact (ih (fun i l h => adj i l (by omega))).append
      (.step (Nat.lt_succ_self _) (adj b hb (by omega)) (.nil _))

lemma toPath (p : Route G v a b k)
    (inj : ∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b → v i = v j → i=j) :
    ∃ q : G.Walk (v a) (v b), q.IsPath ∧ q.length = k ∧
      ∀ x ∈ q.support, ∃ i, a ≤ i ∧ i ≤ b ∧ v i = x := by
  induction p with
  | nil a =>
    refine ⟨.nil,Walk.IsPath.nil,rfl,?_⟩
    intro x hx
    simp at hx
    exact ⟨a,le_rfl,le_rfl,hx.symm⟩
  | @step a b c k h e p ih =>
    obtain ⟨q,g,eq,s⟩ := ih (fun i j i₁ i₂ j₁ j₂ => inj i j (by omega) i₂ (by omega) j₂)
    have bc := p.bounds
    refine ⟨q.cons e,g.cons ?_,by rw [Walk.length_cons,eq],?_⟩
    · intro hx
      obtain ⟨i,l,r,hi⟩ := s _ hx
      have := inj i a (by omega) r le_rfl (by omega) hi
      omega
    intro x hx
    rw [Walk.support_cons,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact ⟨a,le_rfl,by omega,rfl⟩
    obtain ⟨i,l,r,hi⟩ := s x hx
    exact ⟨i,by omega,r,hi⟩

lemma full (p : Route G v a b k) (len : 3 ≤ k) (e : v a = v b)
    (inj : ∀ i j, a < i → i ≤ b → a < j → j ≤ b → v i = v j → i=j) :
    HasLength G k := by
  cases p with
  | nil => omega
  | @step _ c _ m h f p =>
    obtain ⟨q,hq,g,_⟩ := p.toPath (fun i j i₁ i₂ j₁ j₂ => inj i j (by omega) i₂ (by omega) j₂)
    rw [e] at f
    rw [← g] at len ⊢
    exact close hq f.symm (by omega)

theorem replace {ι : Type*} [DecidableEq ι] (A : Finset ι) (l r w : ι → ℕ)
    (ab : a ≤ b) (adj : ∀ i, a ≤ i → i < b → G.Adj (v i) (v (i+1)))
    (bd : ∀ i ∈ A, a ≤ l i ∧ r i ≤ b)
    (len : ∀ i ∈ A, r i = l i + 2*w i + 1)
    (ch : ∀ i ∈ A, G.Adj (v (l i)) (v (r i))) (pack : Pack l r A) :
    ∃ k, a + k + 2 * (∑ i ∈ A, w i) = b ∧ Route G v a b k := by
  induction A using Finset.strongInductionOn generalizing a with
  | _ A ih =>
    by_cases hn : A.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨b-a,by simp; omega,straight ab adj⟩
    obtain ⟨i,hi,hm⟩ := exists_min_image A l hn
    obtain ⟨al,rb⟩ := bd i hi
    have ir := len i hi
    have next : ∀ j ∈ A.erase i, r i ≤ l j ∧ r j ≤ b := by
      intro j hj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      have := hm j hj
      have := len j hj
      have := pack i hi j hj ne.symm
      exact ⟨by omega,(bd j hj).2⟩
    obtain ⟨k,hk,q⟩ := ih (A.erase i) (erase_ssubset hi) rb
      (fun j h => adj j (by omega)) next (fun j h => len j (mem_erase.mp h).2)
      (fun j h => ch j (mem_erase.mp h).2)
      (fun j h t g => pack j (mem_erase.mp h).2 t (mem_erase.mp g).2)
    have u : Route G v a (l i) (l i-a) := straight al (fun j h t => adj j h (by omega))
    exact ⟨_,by rw [← sum_erase_add A w hi]; omega,u.append (.step (by omega) (ch i hi) q)⟩
end Route

structure RingOrder (G : SimpleGraph V) (n : ℕ) where
  v : ℕ → V
  pos : 3 ≤ n
  inj : ∀ i j, i < n → j < n → v i = v j → i=j
  edge : ∀ i, i < n → G.Adj (v i) (v ((i+1)%n))

namespace RingOrder
def ofCycle {x : V} {p : G.Walk x x} (h : p.IsCycle) : RingOrder G p.length where
  v := p.getVert
  pos := h.three_le_length
  inj := by
    intro i j hi hj he
    exact h.getVert_injOn' (by simp only [Set.mem_setOf_eq];omega)
      (by simp only [Set.mem_setOf_eq];omega) he
  edge := by
    intro i hi
    have he := p.adj_getVert_succ hi
    by_cases t : i+1 < p.length
    · rwa [Nat.mod_eq_of_lt t]
    rw [show i+1=p.length by omega,Nat.mod_self,Walk.getVert_zero]
    rwa [show i+1=p.length by omega, Walk.getVert_length] at he

variable (C : RingOrder G n)
def atP (p x : ℕ) := C.v (rot n p x)
lemma along (p i : ℕ) : G.Adj (C.atP p i) (C.atP p (i+1)) := by
  have h := C.pos
  have e := C.edge ((p+i)%n) (Nat.mod_lt _ (by omega))
  rw [Nat.mod_add_mod, Nat.add_assoc] at e
  exact e

lemma distinct {p i j : ℕ} (hp : p < n) (hi : i<n) (hj : j<n)
    (h : C.atP p i = C.atP p j) : i=j :=
  rot_inj hp hi hj (C.inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h)

lemma periodic (p : ℕ) : C.atP p 0 = C.atP p n := by
  simp [atP,rot]
end RingOrder
end CycleLengths
