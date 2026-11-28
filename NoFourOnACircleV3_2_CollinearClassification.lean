import NoFourOnACircleV3_2_SortedLine
import NoFourOnACircleV3_2_OrdinaryOldSpread

/-! # Every collinear four-set is heavy or light with four-site spread -/
namespace NoFourCircle.SquareDeletion
open ThirdLayer ThirdLayer.TwoAxisRoots FirstLineGraph FirstDirections FirstSource
noncomputable section
attribute [local instance] Classical.propDecidable

theorem straight_classify {n r} (hr : 1≤r) (Z : Finset ThirdLayer.Site) (board : Z∈boardFours n) (on : straight Z) :
    heavyLine r Z ∨ Z∈lightLines n r:=by
  have hg:=Finset.mem_powersetCard.mp board
  obtain ⟨a,b,c,nz,line⟩:=on
  by_cases y : b=0
  · left
    have ax:=nz.resolve_right (not_not.mpr y)
    have hv : ((0:ℤ),1)∈heavy r:=Finset.mem_filter.mpr ⟨(mem_box r _).mpr (by simpa [height] using hr),by decide⟩
    obtain ⟨p,hp⟩:=Finset.card_pos.mp (show 0<Z.card by omega)
    refine ⟨_,hv,p,?_⟩
    intro q hq
    have eq:= (line p hp).trans (line q hq).symm
    rw [y,zero_mul,zero_mul,add_zero,add_zero] at eq
    have hx:=mul_left_cancel₀ ax eq
    simp [ThirdLayer.aligned,hx]
  · have inj : (Z:Set ThirdLayer.Site).InjOn Prod.fst:=by
      intro p hp q hq x
      have eq:=(line p hp).trans (line q hq).symm
      have yy : b*p.2=b*q.2:=by change p.1=q.1 at x;rw [x] at eq;linarith
      exact Prod.ext x (mul_left_cancel₀ y yy)
    obtain ⟨z,eq,pq,qr,rs⟩:=abscissa_order Z hg.2 inj
    have pZ : z.p∈Z:=eq ▸ (by simp [colKey] : z.p∈colKey z)
    have qZ : z.q∈Z:=eq ▸ (by simp [colKey] : z.q∈colKey z)
    have rZ : z.r∈Z:=eq ▸ (by simp [colKey] : z.r∈colKey z)
    have sZ : z.s∈Z:=eq ▸ (by simp [colKey] : z.s∈colKey z)
    let d:=CollinearEnumeration.reducedDirection z.p z.s
    let g:ℤ:=Int.gcd (z.s.1-z.p.1) (z.s.2-z.p.2)
    obtain ⟨dx,prim,gx,gy,gpos,heightBound⟩:=normal_data z.p z.s (hg.1 pZ) (hg.1 sZ) (by omega)
    have area (v) (hv : v∈Z) : (z.s.1-z.p.1)*(v.2-z.p.2)=(z.s.2-z.p.2)*(v.1-z.p.1):=by
      have p:=line _ pZ;have s:=line _ sZ;have h:=line _ hv
      apply mul_left_cancel₀ y
      linear_combination (z.s.1-z.p.1)*(h-p)-(v.1-z.p.1)*(s-p)
    by_cases h : height d≤r
    · left;refine ⟨d,Finset.mem_filter.mpr ⟨(mem_box r d).mpr h,Or.inl dx,prim⟩,z.p,?_⟩
      intro v hv;apply decide_eq_true
      apply mul_left_cancel₀ (ne_of_gt gpos)
      change g*(d.1*(v.2-z.p.2))=g*(d.2*(v.1-z.p.1))
      rw [←mul_assoc,←mul_assoc,gx,gy];exact area _ hv
    · right
      refine Finset.mem_filter.mpr ⟨board,z,eq,height d,by omega,heightBound,
        grid_inside (hg.1 pZ),grid_inside (hg.1 qZ),grid_inside (hg.1 rZ),grid_inside (hg.1 sZ),pq,qr,rs,?_,?_,rfl⟩
      · exact sub_eq_zero.mpr (area _ qZ)
      · exact sub_eq_zero.mpr (area _ rZ)

end
end NoFourCircle.SquareDeletion
