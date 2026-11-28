import NoFourOnACircleV3_3_HostThirdLoadCapacity

/-! # The remaining partner multiplier in actual host references -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.PopulationTransfer ThirdLayer.FixedOrder
open ThirdLayer.MergedRootLines ThirdLayer.SquareReference
open FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale LineRecords LineMarkCalculus
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

private theorem ordinary_parts (m:Model) (d p u v:Site) (sp:special d=false) (tag:Bool) :
    m.response d p (if tag then .second u else .first u) true (some tag)=1 ∧
    m.response d p (.both (if tag then v else u) (if tag then u else v)) true (some tag)=m.markSurvival p v :=by
  let val (r:Record Site) := Nibble.product (((occurrences' r).filter (fun z=>decide (z.2≠p))).map (fun z=>
    if some z.1≠some tag then 1-m.occupancy (ProbeGraph.axisOf p z.2) else 1))
  have eq (r:Record Site):m.response d p r true (some tag)=val r:=by
    let xs:=(occurrences' r).filter (fun u=>decide (u.2≠p))
    have raw : m.response d p r true (some tag)=(if special d && !xs.isEmpty then FractionalClipping.total xs (fun v=>m.K d p v.2)/(xs.length:ℚ) else 1)*
        Nibble.product (xs.map (fun u=>(if special d then m.compensate (ProbeGraph.axisOf p u.2) else 1)*(if true && decide (some u.1≠some tag) then 1-m.occupancy (ProbeGraph.axisOf p u.2) else 1))) :=by cases r <;> rfl
    rw [raw];simp only [sp,Bool.false_and,Bool.false_eq_true,if_false,one_mul,Bool.true_and,decide_eq_true_eq];rfl
  rw [eq,eq];cases tag <;> by_cases a:u=p <;> by_cases b:v=p <;> simp [val,occurrences',Nibble.product,Model.markSurvival,a,b,Ne.symm]

private theorem special_parts (m:Model) (d p u v:Site) (sp:special d=true) (off:u≠p) (tag:Bool) :
    let k:=m.K d p;let C:=m.compensate (ProbeGraph.axisOf p u)
    let r:=LineRecords.Record.both (if tag then v else u) (if tag then u else v)
    m.response d p (if tag then .second u else .first u) true (some tag)=C*k u ∧
    m.response d p r true (some tag)=C*(trimmed p k r*survive m p v) :=by
  intro k C r;rw [special_eq m d p sp,special_eq m d p sp]
  cases tag <;> by_cases h:v=p <;> simp [r,C,k,trimmed,occurrences',survive,Nibble.product,off,h] <;> (try constructor) <;> ring


theorem forced_ordinary_exact (D : Data) (w : LoadWindow D) (d p : Site)
    (hp : p∈D.sites) (hd : d∈D.model.dirs) (sp : special d=false) (tag : Bool) (u : Site) :
    D.model.partnerResponse d p tag u=1-referenceSlot D ⟨p,d,!tag⟩ := by
  let m:=D.model
  let x:=if tag then D.α else D.β
  have one:=(ordinary_parts m d p u u sp tag).1
  have pair (v : Site) : m.K d u v*m.response d p (.both (if tag then v else u) (if tag then u else v)) true (some tag)=m.markSurvival p v := by
    rw [(ordinary_parts m d p u v sp tag).2]
    simp [Model.K,sp]
  unfold Model.partnerResponse
  dsimp only
  rw [one,mul_one]
  have funEq : (fun v=>m.K d u v*m.response d p (.both (if tag then v else u) (if tag then u else v)) true (some tag))=m.markSurvival p := funext pair
  change 1-x*m.lambda d p+x*m.lambda d p*average (m.line d p) _=_
  rw [funEq]
  have id:=ordinary_slot_integral D w.positive w.window.positiveR p d hp hd sp x
  cases tag <;> exact id

theorem ordinary_partner_paid (D : Data) (w : LoadWindow D) (d p : Site)
    (hp : p∈D.sites) (hd : d∈D.model.dirs) (sp : special d=false) (tag : Bool) (u : Site) :
    D.reference p (.partner d tag u)*(1-ordinaryPairCap D d/(height d:ℚ))≤1 := by
  let r:=D.reference p (.partner d tag u)
  let g b:=1-referenceSlot D ⟨p,d,b⟩
  have other : 0<g (!tag) := lt_of_lt_of_le (by norm_num) (minimum_slot D w p d hp hd sp (!tag))
  have c:=partnered_policy D w p d hp hd tag u
  rw [slotBase,if_neg (of_decide_eq_false (p:=special d=true) (by rw [sp];decide)),
    ordinary_response_exact D w.positive w.window.positiveR p d hp hd sp,
    forced_ordinary_exact D w d p hp hd sp] at c
  have eq : g false*g true=g tag*g (!tag) := by cases tag <;> simp [mul_comm]
  change r*(g false*g true)≤D.prefactor*g (!tag) at c
  rw [eq,←mul_assoc] at c
  have paid : r*g tag≤D.prefactor := le_of_mul_le_mul_right c other
  have bound := (reference_slot_bounds D w p d hp hd sp tag).2.trans (ordinary_density_sharp D w.positive d p hp hd sp)
  have nn : 0≤r := reference_nonnegative D w p hp _
  have lower : 1-ordinaryPairCap D d/(height d:ℚ)≤g tag := by dsimp only [g];linarith only [bound]
  exact (mul_le_mul_of_nonneg_left lower nn).trans (paid.trans w.prefactor.2)

theorem compensation_nonnegative (D : Data) (w : LoadWindow D) (a : Axis) : 0≤D.model.compensate a :=
  div_nonneg zero_le_one ((sub_nonneg.mpr (w.trial a)).trans (le_max_left ..))

theorem special_partner_le (D : Data) (w : LoadWindow D) (d p : Site)
    (hp : p∈D.sites) (hd : d∈D.model.dirs) (sp : special d=true) (tag : Bool) (u : Site) (off : u≠p) :
    let m:=D.model
    let t:=(if tag then D.α else D.β)*m.lambda d p
    D.reference p (.partner d tag u)≤D.prefactor*m.compensate (ProbeGraph.axisOf p u)*
      forced (m.line d p) t (m.K d) (m.K d p) u := by
  intro m t
  let L:=m.line d p
  let K:=m.K d
  let k:=m.K d p
  let C:=m.compensate (ProbeGraph.axisOf p u)
  have c0 : 0≤C := compensation_nonnegative D w _
  have t0 : 0≤t := mul_nonneg (by cases tag <;> first | exact w.first.1 | exact w.second.1) (model_lambda D w.positive d p hd).1
  have nd : L.Nodup := model_line_nodup D d p
  have z : D.reference p (.partner d tag u)≤D.prefactor*m.partnerResponse d p tag u := by
    simpa only [slotBase,sp,if_true,mul_one] using partnered_policy D w p d hp hd tag u
  have partner : m.partnerResponse d p tag u≤C*forced L t K k u := by
    let r v:=Record.both (if tag then v else u) (if tag then u else v)
    have pval (v) : K u v*m.response d p (r v) true (some tag)≤C*(K u v*((k u+k v)/2)) := by
      rw [(special_parts m d p u v sp off tag).2]
      have bounds:=trim_bounds p k D.H (by linarith only [w.width]) (model_kernel_bounds D w.width d p)
        ⟨(maximal_diagonal D w.width d p p hp).1,fun v=>(maximal_diagonal D w.width d p v hp).2⟩ (r v)
      have gate:=(survival_bounds D w.trial p v).2
      have full : response k (r v)=(k u+k v)/2 := by cases tag <;> simp [r,response,add_comm]
      have le := (mul_le_of_le_one_right bounds.1 gate).trans (bounds.2.1.trans_eq full)
      have factor:=mul_le_mul_of_nonneg_left le (mul_nonneg c0 (model_kernel_bounds D w.width d u v).1)
      change K u v*(C*(trimmed p k (r v)*survive m p v))≤_
      nlinarith only [factor]
    have tail:=avg_mono L nd (fun v _=>pval v)
    rw [avg_scale L nd] at tail
    have one:=(special_parts m d p u u sp off tag).1
    unfold Model.partnerResponse
    dsimp only
    rw [one]
    change (1-t)*(C*k u)+t*average L (fun v=>K u v*m.response d p (r v) true (some tag))≤C*forced L t K k u
    unfold forced
    linarith only [mul_le_mul_of_nonneg_left tail t0,
      show C*((1-t)*k u+t*average L (fun v=>K u v*((k u+k v)/2)))=(1-t)*(C*k u)+t*(C*average L (fun v=>K u v*((k u+k v)/2))) by ring]
  exact z.trans ((mul_le_mul_of_nonneg_left partner w.prefactor.1).trans_eq (by ring))

end
end NoFourCircle.HostThird
