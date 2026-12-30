import CycleLengths.Stock
namespace CycleLengths.Shorten
open Finset Mesh
open scoped Pointwise
variable {n i j w r : ℕ} {s t : Stock} {T M U H X Y Z S W D : Row} {f : ℕ → ℕ}
    {A B : Tip → Prop}

def Exhibit (n : ℕ) (T : Row) (f : ℕ → ℕ) (A B : Tip → Prop) (H : Row) :=
  ∃ x y z N u, ∃ R : Ribbon (basePath n (arrowsE T f)) x y z, Display R T f A B u ∧ R.Table N H

lemma Exhibit.swap (m : Exhibit n T f A B H) : Exhibit n T f B A H := by
  obtain ⟨_,_,_,_,_,_,v,h⟩ := m
  exact ⟨_,_,_,_,_,_,v.swap,h.swap⟩

theorem Staged.add (u : Sound n T f M s) (a : Wired (basePath n (arrowsE T f)) T f)
    (b : Rooms (n+1) w T f s.marks s.used X Y Z) (h : Staged T f s.row X Y Z A B) :
    ∃ t H, Added n T f w s t H ∧ Exhibit n T f A B H := by
  obtain ⟨⟨r,order⟩,pat⟩ := h
  obtain ⟨p,q,x,d,e,k,g,h,z⟩ := pat.select a
  have line := order.line z.x z.y z.z (b.x.run u.intact) (b.y.run u.intact) (b.z.run u.intact)
  obtain ⟨C₀,C₁,C₂,C₃,row,port⟩ := line.decompose
  obtain ⟨_,_,_,R,v⟩ := z.align (u.path.enlarge u.arrows) u.intact b
  have o := z.display v a
  have openR := v.contains u.path.simple r
  obtain ⟨F,sub,inc,lim,fixed,K,pass⟩ := default_four o openR v.anchors z.fixed u.arrows
  obtain ⟨N,m,sm,guard⟩ := b.guard u.guard
  obtain ⟨op,cov⟩ := b.gaps u.intact r z.x z.y z.z
  let H := costsAt (basePath n (arrowsE T f)) p q e k g h (gapsAt s.row (ports r x d e k g h))
  let t : Stock := ⟨twist r p q C₀ C₁ C₂ C₃ K,N,s.used ∪ X ∪ Y ∪ Z,F,s.sums+H⟩
  exact ⟨t,H,⟨X,Y,Z,r,p,q,x,d,e,k,g,h,C₀,C₁,C₂,C₃,_,_,_,K,b,order,z.x,z.y,z.z,row,port,
    op,cov,rfl,m,sm,guard,sub,inc,lim,fixed,pass,rfl,rfl,rfl⟩,_,_,_,_,_,_,o,
    Ribbon.table openR v.anchors⟩

theorem Prepared.add {i j : Tip} (h : Prepared (n+1) r T f s.marks s.used S W D)
    (u : Sound n T f M s) (a : Wired (basePath n (arrowsE T f)) T f)
    (cut : Narrow (2*(n+1)) W w)
    (l : Frame S (lowEnd T f) (highEnd T f) (2*(n+1)) W D i j) :
    ∃ t H, Added n T f (w+r) s t H ∧ Exhibit n T f (bundle T f S D i) (bundle T f S D j) H := by
  obtain ⟨X,Y,Z,b,p⟩ := h.rooms cut u.guard l
  rcases b.stage u.intact p with v|v
  · exact v.add u a b
  obtain ⟨t,H,m,k⟩ := v.add u a b.swap
  exact ⟨t,H,m,k.swap⟩

theorem Prepared.use_feature (h : Prepared (n+1) r T f s.marks s.used S W D)
    (u : Sound n T f M s) (a : Wired (basePath n (arrowsE T f)) T f)
    (cut : Narrow (2*(n+1)) W w)
    (l : Featured S (lowEnd T f) (highEnd T f) (2*(n+1)) W D i) :
    ∃ t H e j, Added n T f (w+r) s t H ∧ Exhibit n T f (bundle T f S D (i,e)) (bundle T f S D j) H := by
  obtain ⟨e,j,z⟩ := l
  rcases z with p|p
  · obtain ⟨_,_,v,k⟩ := h.add u a cut p
    exact ⟨_,_,_,_,v,k⟩
  obtain ⟨_,_,v,k⟩ := h.add u a cut p
  exact ⟨_,_,_,_,v,k.swap⟩
end CycleLengths.Shorten
