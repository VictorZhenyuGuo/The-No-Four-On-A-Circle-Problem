import NoFourOnACircleV3_2_SpecialBase
import NoFourOnACircleV3_2_AsymmetricFamily

/-! # Special crossings of an unordered four-set -/
namespace NoFourCircle.SquareDeletion
open FirstSource ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.ThirdSpread RootTestGeometry
open LightTrapezoid JointPattern.Grid
noncomputable section
attribute [local instance] Classical.propDecidable

theorem light_crossing {n R} (hr : 1≤R) (Z : Finset ThirdLayer.Site) (light : Z∈lightShapes n R)
    (bad : ¬nonSpecial Z) : Z∈exceptionalShapes n R:=by
  obtain ⟨board,⟨⟨x,z⟩,eq,a,b,cop,high,trap⟩⟩:=Finset.mem_filter.mp light
  have make (v : LightTrapezoid.Site×Shape) (t : Trapezoid n a b v.1 v.2) (key : shapeKey v=Z)
      (e : Dir) (cross : parallel (dir e) (point v.1) (point v.2.r)) : Z∈exceptionalShapes n R:=by
    obtain ⟨p,q,r,s,steps,normal,mid⟩:=t
    exact Finset.mem_filter.mpr ⟨board,v,key,a,b,crossingDir e,cop,high,p,q,r,s,steps,normal,mid,(cross_eq ..).mp cross⟩
  obtain ⟨u,v,_,ux,uy,vx,vy⟩:=trap.2.2.2.2.1
  have lo:=reverse_lower trap
  have hi:=reverse_upper trap
  have both:=reverse_upper lo.1
  have crossing (p q : ThirdLayer.Site) (pl : p=x ∨ p=z.q) (qr : q=z.r ∨ q=z.s) (e : Dir)
      (par : parallel (dir e) (point p) (point q)) : Z∈exceptionalShapes n R:=by
    rcases pl with rfl|rfl <;> rcases qr with rfl|rfl
    · exact make _ trap eq e par
    · exact make _ hi.1 (hi.2.trans eq) e par
    · exact make _ lo.1 (lo.2.trans eq) e par
    · exact make _ both.1 (both.2.trans (lo.2.trans eq)) e par
  unfold nonSpecial at bad
  push_neg at bad
  obtain ⟨p,hp,q,hq,neq,e,par⟩:=bad
  have side (j) (hj : j∈Z) : (j=x ∨ j=z.q) ∨ (j=z.r ∨ j=z.s):=by
    rw [←eq] at hj;simp only [shapeKey,Finset.mem_insert,Finset.mem_singleton] at hj;tauto
  rcases side p hp with lowerP|upperP <;> rcases side q hq with lowerQ|upperQ
  · rcases lowerP with rfl|rfl <;> rcases lowerQ with rfl|rfl
    · exact False.elim (neq rfl)
    · exact False.elim (same_base_off e hr cop high _ _ u ux uy neq par)
    · exact False.elim (same_base_off e hr cop high _ _ u ux uy neq.symm (special_symm _ _ _ par))
    · exact False.elim (neq rfl)
  · exact crossing p q lowerP upperQ e par
  · exact crossing q p lowerQ upperP e (special_symm _ _ _ par)
  · rcases upperP with rfl|rfl <;> rcases upperQ with rfl|rfl
    · exact False.elim (neq rfl)
    · exact False.elim (same_base_off e hr cop high _ _ v vx vy neq par)
    · exact False.elim (same_base_off e hr cop high _ _ v vx vy neq.symm (special_symm _ _ _ par))
    · exact False.elim (neq rfl)

end
end NoFourCircle.SquareDeletion
