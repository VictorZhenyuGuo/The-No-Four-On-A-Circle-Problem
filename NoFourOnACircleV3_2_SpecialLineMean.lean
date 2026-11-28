import NoFourOnACircleV3_2_SpecialSurvival

/-! # The exact partner intensity and the mean on each actual special line -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer FirstSource FirstLineGraph FirstDirections PaperScale
open RootTestGeometry RootTestVariance AxisAssignments.AllLine FrozenLine MergedRootLines LineRecords LineMarkCalculus
open scoped BigOperators
noncomputable section

private theorem physical_aver {c n} (E : Construction c n) (d p : Site) (g:Site→ℚ) :
  average ((model E).line d p) g=(((lineSites n (point d) (point p)).map (fun z=>g (loc z))).sum)/((lineSites n (point d) (point p)).length:ℚ) :=by
  have nd:(lineSites n (point d) (point p)).Nodup:=(gridRows_nodup n 0 n).sublist (List.filter_sublist (l:=squarePoints n) (p:=fun q=>decide (parallel (point d) (point p) q)))
  rw [average,total_line_sum,line_cardinal,Fintype.card_coe,Finset.sum_coe_sort (line n (point d) (point p)) (fun z=>g (loc z))];unfold FrozenLine.line;rw [List.sum_toFinset _ nd,List.toFinset_card_of_nodup nd]

theorem actual_lambda {c n} (E : Construction c n) (d p : Site) :
    (model E).lambda d p=((lineSites n (point d) (point p)).length:ℚ)/n :=by
  have nd:(lineSites n (point d) (point p)).Nodup:=(gridRows_nodup n 0 n).sublist List.filter_sublist
  rw [Model.lambda,line_cardinal,Fintype.card_coe];unfold FrozenLine.line;rw [List.toFinset_card_of_nodup nd];rfl

theorem partner_intensity {c n} (E : Construction c n) (d p : Site) (hd:d∈(model E).dirs) (sp:special d=true) {u} (hu:u∈(model E).line d p) :
    let m:=model E;let L:=m.line d p;let k:=m.K d p
    E.α*forced L (E.β*m.lambda d p) (m.K d) k u+E.β*forced L (E.α*m.lambda d p) (m.K d) k u =
      partnerDensity E (point d) (point p) (point u) :=by
  intro m L k
  rw [forced_partner _ _ _ _ _ _ _ (stochastic E d p hd hu).1,actual_lambda,physical_aver]
  unfold partnerDensity
  let raw:=lineSites n (point d) (point p)
  have oh:point u∈raw:=List.mem_filter.mpr ⟨grid_point (Finset.mem_toList.mp (List.mem_filter.mp hu).1),(List.mem_filter.mp hu).2⟩
  have val (p v:Site):m.K d p v=gridKernel n E.H (point p) (point d) (point v):=if_pos sp
  have eq (z:GridPoint) (hz:z∈raw) : m.K d u (loc z)*k (loc z)=gridKernel n E.H (point p) (point d) z*gridKernel n E.H z (point d) (point u) :=by
    rw [val,show k (loc z)=gridKernel n E.H (point p) (point d) z from val p _]
    change gridKernel n E.H (point u) (point d) z*_= _
    rw [symmetry E.H E.width (List.mem_toFinset.mpr oh) (List.mem_toFinset.mpr hz),mul_comm]
  rw [List.map_congr_left eq,show k u=gridKernel n E.H (point p) (point d) (point u) from val p u]

def lineLoss {c n} (E : Construction c n) (d p : Site) :=FractionalClipping.total ((model E).line d p)
    (fun u=>(1-survive (model E) p u)*partnerDensity E (point d) (point p) (point u))/(n:ℚ)

private theorem multiply_average {c n} (E : Construction c n) (d p : Site) (hp:p∈grid n) (f:Site→ℚ) :
    (model E).lambda d p*average ((model E).line d p) f=FractionalClipping.total ((model E).line d p) f/n :=by
  let L:=(model E).line d p
  have pp:p∈L:=List.mem_filter.mpr ⟨Finset.mem_toList.mpr hp,by simp [aligned]⟩
  have nz:(L.length:ℚ)≠0:=Nat.cast_ne_zero.mpr (List.length_pos_of_mem pp).ne'
  unfold Model.lambda average;change (L.length:ℚ)/n*(_/L.length)=_;field_simp

private theorem weighted_loss {c n} (E : Construction c n) (d p : Site) (hd:d∈(model E).dirs) (sp:special d=true) (hp:p∈grid n) :
    let m:=model E;let L:=m.line d p;let k:=m.K d p;let w:=fun u=>1-survive m p u
    expectation L (E.α*m.lambda d p) (E.β*m.lambda d p) (m.K d) (fun r=>response k r*marks w r)=lineLoss E d p :=by
  intro m L k w
  have nd:L.Nodup:=(grid n).nodup_toList.filter _
  have sym (u) (hu:u∈L) (v) (hv:v∈L):m.K d u v=m.K d v u:=by
    have board (z) (h:z∈L) : point z∈FrozenLine.line n (point d) (point p) :=List.mem_toFinset.mpr (List.mem_filter.mpr ⟨grid_point (Finset.mem_toList.mp (List.mem_filter.mp h).1),(List.mem_filter.mp h).2⟩)
    exact (if_pos sp).trans ((symmetry E.H E.width (board u hu) (board v hv)).trans (if_pos sp).symm)
  rw [palm L nd _ _ _ k w sym]
  let x:=m.lambda d p
  let f (b:ℚ) (u:Site):=forced L (b*x) (m.K d) k u
  change E.α*x*average L (fun u=>w u*f E.β u)+E.β*x*average L (fun u=>w u*f E.α u)=_
  rw [show E.α*x=x*E.α by ring,show E.β*x=x*E.β by ring,mul_assoc,mul_assoc,←mul_add,←avg_scale L nd,←avg_scale L nd,←avg_add L nd]
  have agg (u) (hu:u∈L) : E.α*(w u*f E.β u)+E.β*(w u*f E.α u)=w u*partnerDensity E (point d) (point p) (point u) :=by
    have id:=partner_intensity E d p hd sp hu
    change E.α*f E.β u+E.β*f E.α u=_ at id;rw [←id];ring
  rw [avg_congr L nd agg];exact multiply_average E d p hp _

theorem free_line_bounds {c n} (E : Construction c n) (α:0≤E.α ∧ E.α≤1) (β:0≤E.β ∧ E.β≤1)
    (trial:∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1) (d p : Site) (hd:d∈(model E).dirs) (sp:special d=true) (hp:p∈grid n) :
    0≤(model E).freeResponse d p ∧ (model E).freeResponse d p≤1 ∧
      1-(model E).freeResponse d p≤lineLoss E d p+2*E.H/n :=by
  let m:=model E;let L:=m.line d p;let k:=m.K d p;let t:=m.lambda d p
  let P:=E.α*t;let Q:=E.β*t;let K:=m.K d;let w:=fun u=>1-survive m p u
  let integ:=expectation L P Q K;let obs:=fun r=>m.response d p r true none
  let mf:=response k;let lost:=fun r=>mf r*marks w r;let hit:=marks (diagonalHit p)
  have nd:L.Nodup:=(grid n).nodup_toList.filter _
  have len:=lambda_range E d p hd
  have rate (a:ℚ) (pr:0≤a ∧ a≤1) : 0≤a*t ∧ a*t≤1:=⟨mul_nonneg pr.1 len.1,(mul_le_mul pr.2 len.2 len.1 zero_le_one).trans_eq (one_mul _)⟩
  have cmp {f g:Record Site→ℚ} (ok:∀r,f r≤g r) : integ f≤ integ g :=expect_mono L nd P Q K (rate _ α) (rate _ β) (fun u _ v _=>(kernel_bounds_all E d u v).1) (ok _) (fun u _=>⟨ok _,ok _⟩) (fun _ _ _ _=>ok _)
  have bounds:=unforced_bounds E trial d p sp hp
  have upper:=cmp (f:=obs) (g:=mf) (fun r=>(bounds r).2.1)
  have lower:=cmp (f:=mf) (g:=fun r=>(obs r+lost r)+E.H*hit r) (fun r=>(bounds r).2.2)
  have mass:integ mf=1:=full_mark_mean E d p hd hp
  have pos:=cmp (f:=fun _=>0) (g:=obs) (fun r=>(bounds r).1)
  have zero:integ (fun _=>0)=0:=by have h:=expect_scale L nd P Q 0 K mf;simpa only [zero_mul] using h
  change 0≤ integ obs ∧ integ obs≤1 ∧ 1-integ obs≤_
  have hL:integ lost=lineLoss E d p:=weighted_loss E d p hd sp hp
  have iadd (f g:Record Site→ℚ):integ (fun r=>f r+g r)=integ f+integ g:=expect_add L nd P Q K f g
  rw [iadd,iadd,show integ (fun r=>E.H*hit r)=E.H*integ hit from expect_scale L nd P Q E.H K hit,hL,mass] at lower
  have mark:=marginal L nd P Q K (diagonalHit p) (fun _ hu=>(stochastic E d p hd hu).1) (fun _ hu=>(stochastic E d p hd hu).2)
  change integ hit=(P+Q)*average L (diagonalHit p) at mark
  have norm : t*average L (diagonalHit p)=1/(n:ℚ):=by
    rw [multiply_average E d p hp];change ((L.map (diagonalHit p)).sum/(n:ℚ))=_
    rw [←List.sum_toFinset _ nd,show (∑u∈L.toFinset,diagonalHit p u)=1 by
      unfold diagonalHit;rw [Finset.sum_ite_eq' _ _ (fun _=>1),if_pos (show p∈L.toFinset from List.mem_toFinset.mpr (List.mem_filter.mpr ⟨Finset.mem_toList.mpr hp,by simp [aligned]⟩))]]
  have cap:integ hit≤2/(n:ℚ):=by
    change integ hit=(E.α*t+E.β*t)*_ at mark;rw [←add_mul,mul_assoc,norm] at mark
    rw [mark];convert mul_le_mul_of_nonneg_right (add_le_add α.2 β.2) (show 0≤1/(n:ℚ) by positivity) using 1;ring
  have paid:=mul_le_mul_of_nonneg_left cap (show 0≤E.H by linarith only [E.width]);rw [zero] at pos;rw [mass] at upper
  exact ⟨pos,upper,by linarith only [lower,paid,show E.H*(2/(n:ℚ))=2*E.H/n by ring]⟩

end
end NoFourCircle.ThirdLayer.SquareReference
