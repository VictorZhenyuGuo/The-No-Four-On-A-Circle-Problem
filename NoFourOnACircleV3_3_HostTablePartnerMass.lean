import NoFourOnACircleV3_3_HostTableReferenceMass

/-! # The conditional two-label response on a compulsory reflected partner -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

def fixedEntry {β : Type*} (tag : Bool) (u : β) (t : Option β) : Option β×Option β :=
  if tag then (t,some u) else (some u,t)

/-- Fixing the first or the second tag at u leaves the conditional trial
of the other label. The factor of 1/n for the forced site is retained. -/
theorem reference_partner_sum {c n host} (E : HostPopulation.Construction c n host) (i : Index (R n)) (p : Site) (tag : Bool)
    (u : line n host (point (direction (R n) i)) (point p)) :
    let d:=direction (R n) i
    let m:=(HostTransfer.modelData E).model
    let L:=line n host (point d) (point p)
    (∑v : Option L, let w:=fixedEntry tag u v
      independent (atLine d p w.1 w.2) E.α E.β E.H*m.response d p (siteRecord w) true (some tag))=
      ((if tag then E.β else E.α)/(n:ℚ))*m.partnerResponse d p tag (loc u.val) := by
  intro d m L
  let C:ℚ:=Fintype.card L
  have N : C≠0:=Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨u⟩).ne'
  have nn : (n:ℚ)≠0:=Nat.cast_ne_zero.mpr (by have z:=E.positive;omega)
  have avg (g : Site→ℚ) : LineRecords.average (m.line d p) g=(∑x : L,g (loc x.val))/C := by
    rw [LineRecords.average,total_line_sum E d p,line_cardinal E d p]
  have lam : m.lambda d p=C/n :=by rw [Model.lambda,line_cardinal E d p];rfl
  have sym (v : L) : K n host E.H (point d) v u=K n host E.H (point d) u v := by
    by_cases sp:∃e : JointPattern.Grid.Dir,point d=JointPattern.Grid.dir e
    · simp only [K,if_pos sp];exact HostKernel.host_kernel_symmetric E.width (List.mem_toFinset.mp u.prop) (List.mem_toFinset.mp v.prop)
    · simp [K,sp]
  have kd (v : L) : m.K d (loc u.val) (loc v.val)=K n host E.H (point d) u v:=ref_kernel E i p u v
  have card : (↑(line n host (point d) (point p)).card:ℚ)=C:=by simp [C,L]
  have scale (h g : L→ℚ) : (∑x : L,E.α*E.β*h x/(n:ℚ)^(1+1)*(g x))=(E.α*E.β/(n:ℚ)^2)*(∑x : L,h x*g x) :=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro x _;ring
  have ma : m.first=E.α:=rfl
  have mb : m.second=E.β:=rfl
  cases tag <;> rw [Fintype.sum_option,Model.partnerResponse,avg,lam] <;>
    simp only [fixedEntry,Bool.false_eq_true,ite_false,ite_true,atLine,independent,HostFrozenLine.density,size,
      Option.toList_none,Option.toList_some,List.length_nil,List.length_cons,Nat.zero_add,Nat.add_zero,
      siteRecord,pow_one,Fintype.card_coe,card,kd,ma,mb] <;>
    try simp only [sym]
  all_goals rw [scale]; field_simp [N,nn]

/-- Product integration on the actual merged line inventory, with an
arbitrary local function of each two-label record. -/
theorem table_product_expectation {c n host} (E : HostPopulation.Construction c n host) (p q : Site) (pg : p∈(HostTransfer.modelData E).sites) (qg : q∈(HostTransfer.modelData E).sites)
    (U V : Finset (Index (R n))) (weight : Slots p q U V→LineRecords.Record Site→ℚ) :
    let L:=fun k : Slots p q U V=>(HostTransfer.modelData E).model.line (direction (R n) k.val.1) (pivot p q U k.val)
    let frac:=fun k : Slots p q U V=>(HostTransfer.modelData E).model.lambda (direction (R n) k.val.1) (pivot p q U k.val)
    (∑F : Table n host p q U V,(∏k,independent (demands n host p q U V F k) E.α E.β E.H)*(∏k,weight k (siteRecord (F k))))=
      ∏k,LineRecords.expectation (L k) (E.α*frac k) (E.β*frac k) ((HostTransfer.modelData E).model.K (direction (R n) k.val.1)) (weight k) := by
  intro L frac
  let slots:=Slots p q U V
  let f (k : slots) (w : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val)):=
    independent (atLine (direction (R n) k.val.1) (pivot p q U k.val) w.1 w.2) E.α E.β E.H*weight k (siteRecord w)
  have one (k : slots) : (∑w,f k w)=LineRecords.expectation (L k) (E.α*frac k) (E.β*frac k) ((HostTransfer.modelData E).model.K (direction (R n) k.val.1)) (weight k) := by
    rw [Fintype.sum_prod_type]
    apply reference_entry_sum
    unfold pivot;split <;> assumption
  simp_rw [←Finset.prod_mul_distrib]
  change (∑F : Table n host p q U V,∏k,f k (F k))=_
  simp_rw [←one]
  exact (Fintype.prod_sum f).symm

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
