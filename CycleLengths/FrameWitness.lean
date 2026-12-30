import CycleLengths.Frames
namespace CycleLengths.Shorten
open Finset Mesh
variable {ι : Type*} {S : Finset ι} {X Y : ι → ℕ} {n t d : ℕ}
  {F W : Row} {i j : ι} {L : Ladder}

def divide (W F : Row) (t x : ℕ) := 2*level W x + if level F x ≤ t then 0 else 1

lemma Zones.divide (h : Finer n W F) (t : ℕ) : Zones n W F (Shorten.divide W F t) := by
  unfold Shorten.divide
  constructor
  · intro x y e
    have := level_mono F e
    have := level_mono W e
    dsimp only
    split <;> split <;> omega
  · intro x _ y _ e
    split at e <;> split at e <;> omega
  intro x a y b e
  rw [e,h _ a _ b e]

lemma Ready.frame_aux (m : Matching S X Y n) (f : Finer n W F)
    (l : ∀ i ∈ S, level W (X i)<level W (Y i))
    (h : Middle (sides (cluster S (targets X Y (level W)) i) (fun j => level F (Y j)) t)
      (fun j => level F (X j)) (fun j => level F (Y j)) (i,j)) :
    Frame S X Y n W F (i,false) (j,false) := by
  have hi := (mem_filter.mp h.1.1).1
  have lt := l i hi
  have top : level F (Y i) ≤ t := h.1.2.2.1
  have z (x) (hx : x ∈ cluster S (targets X Y (level W)) i) :
      x ∈ S ∧ divide W F t (X x)=2*level W (X i) ∧ level W (Y x)=level W (Y i) := by
    obtain ⟨p,e⟩ := mem_filter.mp hx
    have u : level W (X x)=level W (X i) := congrArg Prod.fst e
    have v : level W (Y x)=level W (Y i) := congrArg Prod.snd e
    have r := f.lt (m.fit _ p).1 (m.fit _ hi).2 (u.trans_lt lt)
    exact ⟨p,by rw [divide,if_pos (r.le.trans top),u,Nat.add_zero],v⟩
  refine ⟨divide W F t,2*level W (X i),2*level W (Y i),2*level W (Y i)+1,
    Zones.divide f t,by omega,by omega,by omega,?_⟩
  apply Middle.map h (fun x => (x,false))
  · intro a ha
    obtain ⟨p,e,q⟩ := z a.1 ha.1
    obtain ⟨r,g,w⟩ := z a.2 ha.2.1
    refine ⟨direction p false,direction r false,e,g,?_,?_⟩
    · change divide W F t (Y a.1)=_
      rw [divide,if_pos ha.2.2.1,q,Nat.add_zero]
    change divide W F t (Y a.2)=_
    rw [divide,if_neg (not_le.mpr ha.2.2.2),w]
  exact fun _ _ _ _ _ a => a

lemma Ready.frame (m : Matching S X Y n) (f : Finer n W F)
    (l : ∀ i ∈ S, level W (X i)<level W (Y i))
    (h : Ready (cluster S (targets X Y (level W)) i)
      (fun j => level F (X j)) (fun j => level F (Y j)) i) :
    ∃ j, Frame S X Y n W F (i,false) (j,false) ∨ Frame S X Y n W F (j,false) (i,false) := by
  obtain ⟨t,j,v⟩ := h
  refine ⟨j,?_⟩
  rcases v with a|a
  · exact .inl (Ready.frame_aux m f l a)
  have e := (mem_filter.mp a.1.1).2
  have z : cluster S (targets X Y (level W)) i=cluster S (targets X Y (level W)) j := by
    simp only [cluster,e]
  rw [z] at a
  exact .inr (Ready.frame_aux m f l a)

def Featured (S : Finset ι) (X Y : ι → ℕ) (n : ℕ) (W F : Row) (i : ι) :=
  ∃ e j, Frame S X Y n W F (i,e) j ∨ Frame S X Y n W F j (i,e)

lemma Ladder.Fits.outer_fine (h : L.Fits n d) : Finer n L.outer L.fine :=
  ((h.first 0 h.steps).trans (h.second 0 h.steps)).trans (h.third 0 h.steps)

theorem Ladder.Hit.featured (h : L.Hit S X Y i) (fit : L.Fits n d) (m : Matching S X Y n)
    (l : ∀ i ∈ S, level L.outer (X i)<level L.outer (Y i)) :
    Featured S X Y n L.outer L.fine i := by
  rcases h with a|⟨a,ha,e,j,p,ne⟩
  · obtain ⟨j,q⟩ := Ready.frame m fit.outer_fine l a
    exact ⟨false,(j,false),q⟩
  exact ⟨e,j,.inl (p.frame m (fit.first a ha) (fit.second a ha) (fit.third a ha) l ne)⟩
end CycleLengths.Shorten
