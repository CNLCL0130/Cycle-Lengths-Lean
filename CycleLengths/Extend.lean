import CycleLengths.Tracks
namespace CycleLengths.Links.Tracks
open Finset SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} {a b : ℕ} {C : Tracks G a b}
  {x y i j r s : ℕ} {A B : ℕ → Prop} {k t : ℤ} {v : V}

lemma Leg.loP (h : C.Leg (C.P.v i) v k A B) (l : x ≤ i) (u : i ≤ a)
    (m : ∀ q, A q → i ≤ q) :
    C.Leg (C.P.v x) v ((i:ℤ)-x+k) (fun q => A q ∨ x ≤ q ∧ q ≤ i) B := by
  rcases l.eq_or_lt with rfl|l
  · exact h.grow (by omega) (fun _ u => .inl u) (fun _ h => h)
  have edge : G.Adj (C.P.v (i-1)) (C.P.v i) := by
    have h' := C.P.edge (i-1) (by omega)
    rwa [show i-1+1=i by omega] at h'
  have w := (C.first (show x ≤ i-1 by omega) (by omega)).link edge h (by intro q hq g;have := m _ g;unfold span at hq;omega) (by intros;contradiction)
  exact w.grow (by omega) (by simp only [span,void,false_or,or_false]; rintro _ (z|z); exact .inr (by omega); exact .inl z)
    (by simp only [void,false_or];intros;assumption)

lemma Leg.hiP (h : C.Leg (C.P.v i) v k A B) (l : i ≤ x) (u : x ≤ a)
    (m : ∀ q, A q → q ≤ i) :
    C.Leg (C.P.v x) v ((x:ℤ)-i+k) (fun q => A q ∨ q ≤ x ∧ i ≤ q) B := by
  rcases l.eq_or_lt with rfl|l
  · exact h.grow (by omega) (fun _ u => .inl u) (fun _ h => h)
  have w := (C.first (show i+1 ≤ x by omega) u).flip.link
    (C.P.edge i (by omega)).symm h (by intro q hq g;have := m _ g;unfold span at hq;omega) (by intros;contradiction)
  exact w.grow (by omega) (by simp only [span,void,false_or,or_false]; rintro _ (z|z); exact .inr (by omega); exact .inl z)
    (by simp only [void,false_or];intros;assumption)

lemma Leg.loQ (h : C.Leg (C.Q.v i) v k A B) (l : x ≤ i) (u : i ≤ b)
    (m : ∀ q, B q → i ≤ q) :
    C.Leg (C.Q.v x) v ((i:ℤ)-x+k) A (fun q => B q ∨ x ≤ q ∧ q ≤ i) := by
  rcases l.eq_or_lt with rfl|l
  · exact h.grow (by omega) (fun _ h => h) (fun _ u => .inl u)
  have edge : G.Adj (C.Q.v (i-1)) (C.Q.v i) := by
    have h' := C.Q.edge (i-1) (by omega)
    rwa [show i-1+1=i by omega] at h'
  have w := (C.second (show x ≤ i-1 by omega) (by omega)).link edge h (by intros;contradiction) (by intro q hq g;have := m _ g;unfold span at hq;omega)
  exact w.grow (by omega) (by simp only [void,false_or];intros;assumption)
    (by simp only [span,void,false_or,or_false]; rintro _ (z|z); exact .inr (by omega); exact .inl z)

lemma Leg.hiQ (h : C.Leg (C.Q.v i) v k A B) (l : i ≤ x) (u : x ≤ b)
    (m : ∀ q, B q → q ≤ i) :
    C.Leg (C.Q.v x) v ((x:ℤ)-i+k) A (fun q => B q ∨ q ≤ x ∧ i ≤ q) := by
  rcases l.eq_or_lt with rfl|l
  · exact h.grow (by omega) (fun _ h => h) (fun _ u => .inl u)
  have w := (C.second (show i+1 ≤ x by omega) u).flip.link
    (C.Q.edge i (by omega)).symm h (by intros;contradiction) (by intro q hq g;have := m _ g;unfold span at hq;omega)
  exact w.grow (by omega) (by simp only [void,false_or];intros;assumption)
    (by simp only [span,void,false_or,or_false]; rintro _ (z|z); exact .inr (by omega); exact .inl z)

lemma Turn.move (h : C.Turn r s k) (p : i ≤ r) (q : j ≤ s) (u : r ≤ a) (v : s ≤ b) :
    C.Turn i j ((r:ℤ)-i+s-j+k) := by
  unfold Turn at *
  have f := ((h.loP p u (fun _ t => t)).flip.loQ q v (fun _ t => t)).flip
  exact f.grow (by omega) (by simp only [ray];intros;omega) (by simp only [ray];intros;omega)

def LR (C : Tracks G a b) (x y i j : ℕ) (k : ℤ) :=
  C.Leg (C.P.v x) (C.Q.v j) k (span x y) (span i j)
def RL (C : Tracks G a b) (x y i j : ℕ) (k : ℤ) :=
  C.Leg (C.P.v y) (C.Q.v i) k (span x y) (span i j)

lemma LR.extend (h : C.LR x y i j k) (l : r ≤ x) (u : j ≤ s) (xa : x ≤ a) (sb : s ≤ b) :
    C.LR r y i s ((x:ℤ)-r+s-j+k) := by
  unfold LR at *
  have f := ((h.loP l xa (fun _ t => t.1)).flip.hiQ u sb (fun _ t => t.2)).flip
  have xy : x ≤ y := by
    obtain ⟨w,_,_,m⟩ := h
    rcases m _ w.start_mem_support with ⟨z,hz,t,e⟩|⟨z,hz,_,e⟩
    · exact t.1.trans t.2
    exact False.elim (C.sep x xa z hz e.symm)
  have ij : i ≤ j := by
    obtain ⟨w,_,_,m⟩ := h
    rcases m _ w.end_mem_support with ⟨z,hz,_,e⟩|⟨z,_,t,_⟩
    · exact False.elim (C.sep z hz j (by omega) e)
    exact t.1.trans t.2
  exact f.grow (by omega) (by simp only [span];intros;omega) (by simp only [span];intros;omega)

lemma RL.extend (h : C.RL x y i j k) (l : y ≤ r) (u : s ≤ i) (ra : r ≤ a) (ib : i ≤ b)
    (xy : x ≤ y) (ij : i ≤ j) :
    C.RL x r s j ((r:ℤ)-y+i-s+k) := by
  unfold RL at *
  have f := ((h.hiP l ra (fun _ t => t.2)).flip.loQ u ib (fun _ t => t.1)).flip
  exact f.grow (by omega) (by simp only [span];intros;omega) (by simp only [span];intros;omega)

lemma simple (p : x ≤ a) (q : y ≤ b) (e : G.Adj (C.P.v x) (C.Q.v y)) :
    C.LR x x y y 1 ∧ C.RL x x y y 1 := by
  have h : C.LR x x y y 1 := ((C.first (le_refl x) p).link e (C.second (le_refl y) q)
    (by intros;contradiction) (by intros;contradiction)).grow (by omega)
      (by simp [void]) (by simp [void])
  exact ⟨h,h⟩

lemma bridge {d e : ℕ} {m : ℤ} (f : C.LR i x y (s-1) k)
    (g : C.RL d (r-1) j e t) (h : C.Turn r s m)
    (ix : i ≤ x) (xd : x < d) (dr : d < r) (ra : r ≤ a)
    (je : j ≤ e) (ey : e < y) (ys : y < s) (sb : s ≤ b) :
    C.Turn i j (k+t+m+2) := by
  unfold LR at f
  unfold RL at g
  unfold Turn at *
  have ep : G.Adj (C.P.v r) (C.P.v (r-1)) := by
    have w := (C.P.edge (r-1) (by omega)).symm
    rwa [show r-1+1=r by omega] at w
  have eq : G.Adj (C.Q.v (s-1)) (C.Q.v s) := by
    have w := C.Q.edge (s-1) (by omega)
    rwa [show s-1+1=s by omega] at w
  have c := f.link eq h.flip (by simp only [span,ray];intros;omega)
    (by simp only [span,ray];intros;omega)
  have z := c.link ep g (by simp only [span,ray];intros;omega)
    (by simp only [span,ray];intros;omega)
  exact z.grow (by omega) (by simp only [span,ray];intros;omega)
    (by simp only [span,ray];intros;omega)
end CycleLengths.Links.Tracks
