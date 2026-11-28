import NoFourOnACircleV3_3_HostThirdSpecial

/-! # The exact mean and charged loss of every special host line -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.SquareReference ThirdLayer.PopulationTransfer
open FirstSource RootTestGeometry RootTestVariance HostKernel HostRecords
open LineRecords LineMarkCalculus
noncomputable section
open scoped BigOperators

private theorem physical_average (D : Data) (d p : ThirdLayer.Site) (g : ThirdLayer.Site → ℚ) :
    average (D.model.line d p) g =
      ((line D.n D.host (point d) (point p)).map (fun z => g (loc z))).sum /
        ((line D.n D.host (point d) (point p)).length:ℚ) := by
  rw [model_line]
  simp only [average, FractionalClipping.total, List.map_map, List.length_map, Function.comp_def]

theorem actual_lambda (D : Data) (d p : ThirdLayer.Site) :
    D.model.lambda d p=((line D.n D.host (point d) (point p)).length:ℚ)/D.n := by
  rw [Model.lambda, model_line, List.length_map]
  rfl

theorem partner_intensity (D : Data) (hh : 2 < D.H) (d p : ThirdLayer.Site)
    (sp : special d=true) {u : ThirdLayer.Site} (hu : u∈D.model.line d p) :
    let m:=D.model; let L:=m.line d p; let k:=m.K d p
    D.α*forced L (D.β*m.lambda d p) (m.K d) k u+
      D.β*forced L (D.α*m.lambda d p) (m.K d) k u =
        D.partnerDensity (point d) (point p) (point u) := by
  intro m L k
  rw [forced_partner _ _ _ _ _ _ _ (model_stochastic D hh d p hu).1,
    actual_lambda, physical_average]
  unfold Data.partnerDensity
  let raw := line D.n D.host (point d) (point p)
  have oh : point u∈raw := (model_line_point D d p u).mp hu
  have val (p v : ThirdLayer.Site) : m.K d p v=kernel D.n D.host D.H (point d) (point p) (point v) := if_pos sp
  have eq (z : GridPoint) (hz : z∈raw) :
      m.K d u (loc z)*k (loc z)=
        kernel D.n D.host D.H (point d) (point p) z * kernel D.n D.host D.H (point d) z (point u) := by
    rw [val, show k (loc z)=kernel D.n D.host D.H (point d) (point p) z from val p _]
    change kernel D.n D.host D.H (point d) (point u) z * _ = _
    rw [host_kernel_symmetric hh oh hz, mul_comm]
  rw [List.map_congr_left eq, show k u=kernel D.n D.host D.H (point d) (point p) (point u) from val p u]
  rfl

def lineLoss (D : Data) (d p : ThirdLayer.Site) := FractionalClipping.total (D.model.line d p)
  (fun u => (1-survive D.model p u)*D.partnerDensity (point d) (point p) (point u))/(D.n:ℚ)

private theorem multiply_average (D : Data) (d p : Site) (hp:p∈D.sites) (f:Site→ℚ) :
    D.model.lambda d p*average (D.model.line d p) f=FractionalClipping.total (D.model.line d p) f/D.n :=by
  let L:=D.model.line d p
  have pp:p∈L:=List.mem_filter.mpr ⟨hp,by simp [aligned]⟩
  have nz:(L.length:ℚ)≠0:=Nat.cast_ne_zero.mpr (List.length_pos_of_mem pp).ne'
  unfold Model.lambda average;change (L.length:ℚ)/D.n*(_/L.length)=_;field_simp

private theorem weighted_loss (D : Data) (hh : 2 < D.H) (d p : Site) (_hd:d∈D.model.dirs) (sp:special d=true) (hp:p∈D.sites) :
    let m:=D.model;let L:=m.line d p;let k:=m.K d p;let w:=fun u=>1-survive m p u
    expectation L (D.α*m.lambda d p) (D.β*m.lambda d p) (m.K d) (fun r=>response k r*marks w r)=lineLoss D d p :=by
  intro m L k w
  have nd:L.Nodup:=model_line_nodup D d p
  have sym (u) (hu:u∈L) (v) (hv:v∈L) : m.K d u v=m.K d v u :=
    model_kernel_symmetric D hh d p hu hv
  rw [palm L nd _ _ _ k w sym]
  let x:=m.lambda d p
  let f (b:ℚ) (u:Site):=forced L (b*x) (m.K d) k u
  change D.α*x*average L (fun u=>w u*f D.β u)+D.β*x*average L (fun u=>w u*f D.α u)=_
  rw [show D.α*x=x*D.α by ring,show D.β*x=x*D.β by ring,mul_assoc,mul_assoc,←mul_add,←avg_scale L nd,←avg_scale L nd,←avg_add L nd]
  have agg (u) (hu:u∈L) : D.α*(w u*f D.β u)+D.β*(w u*f D.α u)=w u*D.partnerDensity (point d) (point p) (point u) :=by
    have id:=partner_intensity D hh d p sp hu
    change D.α*f D.β u+D.β*f D.α u=_ at id;rw [←id];ring
  rw [avg_congr L nd agg];exact multiply_average D d p hp _

theorem free_line_bounds (D : Data) (np : 0 < D.n) (hh : 2 < D.H) (α:0≤D.α ∧ D.α≤1) (β:0≤D.β ∧ D.β≤1)
    (trial:∀a,D.occupancy a≤1) (d p : Site) (hd:d∈D.model.dirs) (sp:special d=true) (hp:p∈D.sites) :
    0≤D.model.freeResponse d p ∧ D.model.freeResponse d p≤1 ∧
      1-D.model.freeResponse d p≤lineLoss D d p+2*D.H/D.n :=by
  let m:=D.model;let L:=m.line d p;let k:=m.K d p;let t:=m.lambda d p
  let P:=D.α*t;let Q:=D.β*t;let K:=m.K d;let w:=fun u=>1-survive m p u
  let integ:=expectation L P Q K;let obs:=fun r=>m.response d p r true none
  let mf:=response k;let lost:=fun r=>mf r*marks w r;let hit:=marks (diagonalHit p)
  have nd:L.Nodup:=model_line_nodup D d p
  have len:=model_lambda D np d p hd
  have rate (a:ℚ) (pr:0≤a ∧ a≤1) : 0≤a*t ∧ a*t≤1:=⟨mul_nonneg pr.1 len.1,(mul_le_mul pr.2 len.2 len.1 zero_le_one).trans_eq (one_mul _)⟩
  have cmp {f g:Record Site→ℚ} (ok:∀r,f r≤g r) : integ f≤ integ g :=expect_mono L nd P Q K (rate _ α) (rate _ β) (fun u _ v _=>(model_kernel_bounds D hh d u v).1) (ok _) (fun u _=>⟨ok _,ok _⟩) (fun _ _ _ _=>ok _)
  have bounds:=unforced_bounds D hh trial d p sp hp
  have upper:=cmp (f:=obs) (g:=mf) (fun r=>(bounds r).2.1)
  have lower:=cmp (f:=mf) (g:=fun r=>(obs r+lost r)+D.H*hit r) (fun r=>(bounds r).2.2)
  have mass:integ mf=1:=full_mark_mean D hh d p hp
  have pos:=cmp (f:=fun _=>0) (g:=obs) (fun r=>(bounds r).1)
  have zero:integ (fun _=>0)=0:=by have h:=expect_scale L nd P Q 0 K mf;simpa only [zero_mul] using h
  change 0≤ integ obs ∧ integ obs≤1 ∧ 1-integ obs≤_
  have hL:integ lost=lineLoss D d p:=weighted_loss D hh d p hd sp hp
  have iadd (f g:Record Site→ℚ):integ (fun r=>f r+g r)=integ f+integ g:=expect_add L nd P Q K f g
  rw [iadd,iadd,show integ (fun r=>D.H*hit r)=D.H*integ hit from expect_scale L nd P Q D.H K hit,hL,mass] at lower
  have mark:=marginal L nd P Q K (diagonalHit p) (fun _ hu=>(model_stochastic D hh d p hu).1) (fun _ hu=>(model_stochastic D hh d p hu).2)
  change integ hit=(P+Q)*average L (diagonalHit p) at mark
  have norm : t*average L (diagonalHit p)=1/(D.n:ℚ):=by
    rw [multiply_average D d p hp];change ((L.map (diagonalHit p)).sum/(D.n:ℚ))=_
    rw [←List.sum_toFinset _ nd,show (∑u∈L.toFinset,diagonalHit p u)=1 by
      unfold diagonalHit;rw [Finset.sum_ite_eq' _ _ (fun _=>1),if_pos (show p∈L.toFinset from List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hp,by simp [aligned]⟩))]]
  have cap:integ hit≤2/(D.n:ℚ):=by
    change integ hit=(D.α*t+D.β*t)*_ at mark;rw [←add_mul,mul_assoc,norm] at mark
    rw [mark];convert mul_le_mul_of_nonneg_right (add_le_add α.2 β.2) (show 0≤1/(D.n:ℚ) by positivity) using 1;ring
  have paid:=mul_le_mul_of_nonneg_left cap (show 0≤D.H by linarith only [hh]);rw [zero] at pos;rw [mass] at upper
  exact ⟨pos,upper,by linarith only [lower,paid,show D.H*(2/(D.n:ℚ))=2*D.H/D.n by ring]⟩

end
end NoFourCircle.HostThird
