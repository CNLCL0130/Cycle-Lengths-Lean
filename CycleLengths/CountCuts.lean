import CycleLengths.SwitchLeaves
namespace CycleLengths.Cutting
open Finset Mesh SimpleGraph Shorten Arrangement
universe v
variable {V : Type v} {G : SimpleGraph V} {n m a b c t d h j l g r i u x y z k : ℕ}
    {C : RingOrder G n} {Q : Segment G n} {T M P Y X U W : Row} {f : ℕ → ℕ}
    {N : List ℕ} {E : LinksSet}

variable {p q : ℕ → ℕ}

def CountRule (m d t a : ℕ) :=
  ∀ n h j l g, Segment.suitable 2400 t a n h j l g →
  ∀ {V : Type v} [Fintype V] {G : SimpleGraph V} (Q : Segment G n) (Y W : Row) (p q),
    Q.Partition Y h j l g → Closes Q → Seats Q Y W p q m →
    #Y+2*max #(front W p q) #(front W q p) ≤ 6*small G (n+1)+((n+1)/d+6) ∧
    #Y ≤ 5*small G (n+1)+Segment.nu Q.chords+((n+1)/d+6)

lemma count_rule (m d : ℕ) (dp : 0<d) : ∃ t a : ℕ, 0<t ∧ CountRule.{v} m d t a := by
  obtain ⟨t,a,tp,b⟩ := Segment.lemma3_2.{v} m 2400 d dp
  refine ⟨t,a,tp,?_⟩
  intro n h j l g v V _ G Q Y W p q u o seats
  obtain ⟨C,E,e,c,s,r⟩ := seats.earlier
  obtain ⟨U,H,f,y,z,l'⟩ := seats.later u.1
  obtain ⟨r₁,r₂⟩ := b _ _ _ _ _ v Q Y C U E H u e f c y s z
  rw [r,l'] at r₁
  have := o.count
  omega

def Fits (t a n h j l g : ℕ) :=
  ∀ b ≤ j, ∀ c ≤ l, ∀ e ≤ g, Segment.suitable 2400 t a n h b c e

variable [Fintype V]
theorem both_cuts (rule : CountRule.{v} m d t a)
    (size : Fits t a n h j l g) (o : Closes Q) (hn : 0<n)
    (v : Excluding Q Y h j l g) (w : Seats Q Y W p q m) (nz : ∀ i ∈ W, p i ≠ 0) :
    ∃ R L, #W=R+L+#(rootSet W q) ∧
      #Y+2*max (R+#(rootSet W q)) L ≤ 6*small G (n+1)+((n+1)/d+6) ∧
      #Y+2*max R (L+#(rootSet W q)) ≤ 6*small G (n+1)+((n+1)/d+6) := by
  obtain ⟨A,I,J,K,x,y,z,f,b⟩ := v
  have s := b.partition hn
  have v₁ := (rule _ _ _ _ _ (size _ x _ y _ z) _ _ _ _ _ s o w).1
  have s' := (moved_scheme o s.1 f b).partition hn
  have v₂ := (rule _ _ _ _ _ (size _ (card_image_le.trans x) _ y _ z) _ _ _ _ _ s'
    (turn_closes o hn) (w.turn o s.1)).1
  obtain ⟨e₁,e₂,e₃⟩ := w.swing o s.1 nz
  rw [moved_size s.1,e₁] at v₂
  rw [e₂] at v₁
  exact ⟨_,_,e₃,v₂,v₁⟩

theorem plain_cut (rule : CountRule.{v} 0 d t a)
    (size : Fits t a n h j l g) (o : Closes Q) (hn : 0<n)
    (v : Excluding Q Y h j l g) :
    #Y ≤ 6*small G (n+1)+((n+1)/d+6) ∧
    #Y ≤ 5*small G (n+1)+Segment.nu Q.chords+((n+1)/d+6) := by
  obtain ⟨A,I,J,K,x,y,z,_,b⟩ := v
  have w : Seats Q Y ∅ id id 0 := by constructor <;> simp
  obtain ⟨u,e⟩ := rule _ _ _ _ _ (size _ x _ y _ z) _ _ _ _ _ (b.partition hn) o w
  exact ⟨by omega,e⟩
end CycleLengths.Cutting
