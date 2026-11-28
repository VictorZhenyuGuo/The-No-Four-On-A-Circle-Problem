import NoFourOnACircleV3_3_HostThirdLoadCancellation

/-! # Frozen-line capacities for the actual host reference weights -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.PopulationTransfer ThirdLayer.FixedOrder
open ThirdLayer.MergedRootLines ThirdLayer.SquareReference
open FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale LineRecords
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def Data.lineReference (D : Data) (d p : Site) (F : Record Site) : ℚ :=
  2*D.prefactor*D.model.lineReference d p F

def Data.axisReference (D : Data) (d : Direction) (a : Axis) : ℚ :=
  2*D.prefactor*D.model.axisReference d a

theorem line_reference_sum (D : Data) (d p : Site) (F : Record Site) :
    D.lineReference d p F=(∑x∈(D.model.line d p).toFinset,D.reference x (.fixed d F))/(D.n:ℚ) := by
  dsimp only [Data.lineReference,Model.lineReference,Data.reference]
  rw [show D.model.n=D.n from rfl]
  rw [FractionalClipping.total,←List.sum_toFinset _ (model_line_nodup D d p),←Finset.mul_sum]
  ring

theorem reference_nonnegative (D : Data) (w : LoadWindow D) (p : Site) (hp : p∈D.sites) (r : Policy) :
    0≤D.reference p r := by
  let m:=D.model
  let f (d : Site) := match r with
    | .free=>m.freeResponse d p
    | .fixed d' F=>if d=d' then m.response d p F true none else m.freeResponse d p
    | .partner d' tag u=>if d=d' then m.partnerResponse d p tag u else m.freeResponse d p
  have nn d (hd : d∈m.dirs) : 0≤f d := by
    cases r with
    | free=>exact (base_bounds D w p d hp hd).1
    | fixed a F=>dsimp only [f];split;exact reference_response_nonnegative D w ..;exact (base_bounds D w p d hp hd).1
    | partner a tag u=>dsimp only [f];split;exact reference_partner_nonnegative D w d p hd tag u;exact (base_bounds D w p d hp hd).1
  have prod (ds : List Direction) (includeAll : ∀d∈ds,d∈m.dirs) : 0≤Nibble.product (ds.map f) := by
    induction ds with
    | nil=>exact zero_le_one
    | cons d ds ih=>exact mul_nonneg (nn d (includeAll _ List.mem_cons_self)) (ih (fun e h=>includeAll _ (List.mem_cons_of_mem _ h)))
  have v:=div_nonneg (prod _ (fun _ h=>h)) (mul_nonneg (by norm_num : (0:ℚ)≤2)
    (model_G_positive D w.window w.positive w.first w.second p hp).le)
  apply mul_nonneg (mul_nonneg (by norm_num) w.prefactor.1)
  cases r <;> exact v

theorem same_model_line (D : Data) (d p x : Site) (along : aligned d p x=true) :
    D.model.line d p=D.model.line d x := by
  have predicates : aligned d p=aligned d x := by
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [←intercept_iff,←intercept_iff,(intercept_iff ..).mpr along]
  change D.sites.filter (aligned d p)=D.sites.filter (aligned d x)
  rw [predicates]

theorem line_length_height (D : Data) (d p : Site) (hd : d∈D.model.dirs) :
    (D.model.line d p).length*height d≤D.n+height d := by
  let L:=D.model.line d p
  by_cases empty:L=[]
  · change L.length*height d≤_
    simp [empty]
  · obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil L empty
    have hr:=List.mem_filter.mp hy
    have eq:=same_model_line D d p y hr.2
    let V:=D.model.line d y
    have nd:V.Nodup:=model_line_nodup D d y
    have yp:y∈V:=model_self D d y hr.1
    have a:(prunedHostLine D d y).toFinset=V.toFinset.erase y := by
      ext u
      simp [V,prunedHostLine,Model.line,and_comm,and_assoc]
    have nd':(prunedHostLine D d y).Nodup:=nd.filter _
    have add : V.length=(prunedHostLine D d y).length+1 := by
      rw [←List.toFinset_card_of_nodup nd,←List.toFinset_card_of_nodup nd',a]
      exact (Finset.card_erase_add_one (List.mem_toFinset.mpr yp)).symm
    rw [eq]
    change V.length*height d≤_
    rw [add,Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (pruned_host_length D d y hr.1 (Finset.mem_filter.mp (Finset.mem_toList.mp hd)).2.2) _

private theorem ideal_line (D : Data) (w : LoadWindow D) (d p : Site) (F : Record Site)
    (sf : supportedRecord (D.sites.toFinset.filter (fun x=>aligned d p x=true)) F) :
    (∑x∈(D.model.line d p).toFinset,response (D.model.K d x) F)=((D.model.line d p).length:ℚ) := by
  let L:=D.model.line d p
  have nd:L.Nodup:=model_line_nodup D d p
  have line_support : L.toFinset=D.sites.toFinset.filter (fun x=>aligned d p x=true) := by
    change (D.sites.filter (aligned d p)).toFinset=D.sites.toFinset.filter (fun x=>aligned d p x=true)
    ext x
    simp only [List.mem_toFinset,List.mem_filter,Finset.mem_filter]
  rw [←line_support] at sf
  have col (v : Site) (hv : v∈L.toFinset) : (∑x∈L.toFinset,D.model.K d x v)=(L.length:ℚ) := by
    have h : average L (fun x=>D.model.K d x v)=1 := (model_stochastic D w.width d p (List.mem_toFinset.mp hv)).2
    rw [LineMarkCalculus.avg_fin L nd] at h
    simpa using (div_eq_iff (by exact_mod_cast (List.length_pos_of_mem (List.mem_toFinset.mp hv)).ne' : (L.length:ℚ)≠0)).mp h
  cases F with
  | empty=>simp [response];exact List.toFinset_card_of_nodup nd
  | first u=>exact col u (sf.1 _ rfl)
  | second u=>exact col u (sf.2 _ rfl)
  | both u v=>
    change (∑x∈L.toFinset,(D.model.K d x u+D.model.K d x v)/2)=_
    simp only [div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib,col u (sf.1 _ rfl),col v (sf.2 _ rfl)]
    ring

theorem ordinary_response_unit (D : Data) (w : LoadWindow D) (d p : Site) (sp : special d=false) (F : Record Site) :
    D.model.response d p F true none≤1 := by
  let g (u : Bool×Site) := 1-D.occupancy (ProbeGraph.axisOf p u.2)
  have prod (xs : List (Bool×Site)) : 0≤Nibble.product (xs.map g) ∧ Nibble.product (xs.map g)≤1 := by
    induction xs with
    | nil=>exact ⟨zero_le_one,le_rfl⟩
    | cons u xs ih=>
      have b0:=occupancy_nonnegative D w.width w.first.1 w.second.1 (ProbeGraph.axisOf p u.2)
      have b1:=w.trial (ProbeGraph.axisOf p u.2)
      have g0:0≤g u:=sub_nonneg.mpr b1
      have g1:g u≤1:=by dsimp [g];linarith only [b0]
      exact ⟨mul_nonneg g0 ih.1,(mul_le_mul g1 ih.2 ih.1 zero_le_one).trans_eq (one_mul _)⟩
  unfold Model.response
  simp only [sp,Bool.false_and,Bool.false_eq_true,if_false,one_mul,Bool.true_and,decide_eq_true_eq]
  exact (prod _).2

/-- The density prefactor is included. These are the same normalized line
quotas as in the square construction, with only the explicit boundary term. -/
theorem line_capacity (D : Data) (w : LoadWindow D) (d p : Site) (hd : d∈D.model.dirs)
    (F : Record Site) (sf : supportedRecord (D.sites.toFinset.filter (fun x=>aligned d p x=true)) F) :
    D.lineReference d p F≤min 1 (4/(height d:ℚ))+2/(D.n:ℚ) := by
  let L:=D.model.line d p
  have nr : (0:ℚ)<D.n := Nat.cast_pos.mpr w.positive
  have site (x) (hx : x∈L.toFinset) : x∈D.sites := (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
  let f x:=D.reference x (.fixed d F)
  rw [line_reference_sum]
  cases sp:special d with
  | true=>
    have ht:height d=1:=of_decide_eq_true sp
    have per (x) (hx : x∈L.toFinset) : f x≤response (D.model.K d x) F := by
      have q:=fixed_policy D w x d (site x hx) hd F
      have u:=(unforced_bounds D w.width w.trial d x sp (site x hx) F).2.1
      have non:=reference_response_nonnegative D w d x F none
      have scaled:=mul_le_of_le_one_left non w.prefactor.2
      simpa only [slotBase,sp,if_true,mul_one] using q.trans (scaled.trans u)
    have sum:=Finset.sum_le_sum per
    rw [ideal_line D w d p F sf] at sum
    have len : (L.length:ℚ)≤D.n := by exact_mod_cast model_line_length D d p (model_direction_nonzero D d hd)
    rw [ht]
    norm_num
    apply (div_le_iff₀ nr).mpr
    have eq : (1+2/(D.n:ℚ))*D.n=D.n+2 := by field_simp
    rw [eq]
    linarith only [sum,len]
  | false=>
    have ht:=ordinary_height d hd sp
    have h0 : (0:ℚ)<height d := by exact_mod_cast (by omega : 0<height d)
    have per (x) (hx : x∈L.toFinset) : f x≤2 := by
      have q:=fixed_policy D w x d (site x hx) hd F
      have u:=ordinary_response_unit D w d x sp F
      have nn:=reference_nonnegative D w x (site x hx) (.fixed d F)
      have g:=(base_bounds D w x d (site x hx) hd).2.2
      have paid:=mul_le_mul_of_nonneg_left g nn
      have nresponse:=reference_response_nonnegative D w d x F none
      have scaled:=mul_le_of_le_one_left nresponse w.prefactor.2
      dsimp only [f] at *
      linarith only [q,u,paid,scaled]
    have sum:=Finset.sum_le_sum per
    rw [Finset.sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup (model_line_nodup D d p)] at sum
    have ls : (L.length:ℚ)*(height d:ℚ)≤D.n+(height d:ℚ) := by exact_mod_cast line_length_height D d p hd
    have len : (L.length:ℚ)≤D.n/(height d:ℚ)+1 :=
      ((le_div_iff₀ h0).mpr ls).trans_eq (by field_simp)
    have lead : 2/(height d:ℚ)≤min 1 (4/(height d:ℚ)) :=
      le_min ((div_le_one h0).mpr (by exact_mod_cast ht)) (div_le_div_of_nonneg_right (by norm_num) h0.le)
    apply le_trans _ (add_le_add lead (le_refl (2/(D.n:ℚ))))
    apply (div_le_iff₀ nr).mpr
    have eq : (2/(height d:ℚ)+2/(D.n:ℚ))*D.n=2*((D.n:ℚ)/height d+1) := by field_simp
    rw [eq]
    linarith only [sum,len]

end
end NoFourCircle.HostThird
