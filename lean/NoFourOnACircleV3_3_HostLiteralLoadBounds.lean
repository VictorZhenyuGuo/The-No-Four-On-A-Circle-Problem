import NoFourOnACircleV3_3_HostThirdObservedExcess
import NoFourOnACircleV3_3_PaperOrdinaryBounds

/-! The stronger, prefactor-retaining intermediate load table in Sections 6
and 8. These statements concern actual host references and geometric axes. -/
namespace NoFourCircle.HostLiteralLoadBounds
open HostThird ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots
open ThirdLayer.PopulationTransfer ThirdLayer.FixedOrder ThirdLayer.SquareReference
open FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale SecondGraph HostKernel SpecialRanks LineRecords
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

def pairCap (D : Data) (d : Direction) : ℚ :=
  1/(OrdinaryAxis.index d.1 d.2:ℚ)+1/D.n

def denominator (D : Data) : ℚ := 9/10-1/D.n

theorem pair_density (D : Data) (np : 0<D.n) (i : SecondGraph.Dir (R D.n)) (s : ℤ)
    (sp : special (direction (R D.n) i)=false) :
    D.model.pairDensity (commonAxis i s) ≤ pairCap D (direction (R D.n) i) := by
  apply (pair_density_bound D i s).trans
  exact PaperOrdinaryBounds.pair_density D.n _ s np
    (Finset.mem_filter.mp (direction_mem (R D.n) i)).2.2
    (ordinary_height _ (List.get_mem ..) sp)

theorem ordinary_density (D : Data) (np : 0<D.n) (d p : Site)
    (hp : p∈D.sites) (mem : d∈D.model.dirs) (sp : special d=false) :
    ordinaryDensity D.model d p ≤ pairCap D d/(height d:ℚ) := by
  let L:=prunedHostLine D d p
  let v:=fun u=>D.model.pairDensity (ProbeGraph.axisOf p u)
  have hpos : (0:ℚ)<height d := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) (ordinary_height d mem sp))
  have npos : (0:ℚ)<D.n := Nat.cast_pos.mpr np
  have cap0 : 0≤pairCap D d := by unfold pairCap; positivity
  have each (u) (hu : u∈L) : v u≤pairCap D d := by
    obtain ⟨inside,ne⟩:=List.mem_filter.mp hu
    obtain ⟨hu,along⟩:=List.mem_filter.mp inside
    obtain ⟨i,s,rfl,eq⟩:=axis_along d p u mem (site_grid D hp) (site_grid D hu)
      (of_decide_eq_true ne).symm along
    change D.model.pairDensity (ProbeGraph.axisOf p u)≤_
    rw [eq]
    exact pair_density D np i s sp
  have sum : FractionalClipping.total L v≤(L.length:ℚ)*pairCap D d := by
    exact (List.sum_le_sum (fun u hu=>each u hu)).trans_eq (by simp)
  have geo : (L.length:ℚ)*(height d:ℚ)≤D.n := by
    exact_mod_cast pruned_host_length D d p hp (Finset.mem_filter.mp (Finset.mem_toList.mp mem)).2.2
  change FractionalClipping.total L v/(D.n:ℚ)≤_
  apply (div_le_div_iff₀ npos hpos).mpr
  have a:=mul_le_mul_of_nonneg_right sum hpos.le
  have b:=mul_le_mul_of_nonneg_right geo cap0
  nlinarith only [a,b]

theorem ordinary_density_tenth (D : Data) (np : 0<D.n) (d p : Site)
    (hp : p∈D.sites) (mem : d∈D.model.dirs) (sp : special d=false) :
    ordinaryDensity D.model d p ≤ 1/10+1/(D.n:ℚ) := by
  have ht:=ordinary_height d mem sp
  have hpos : (0:ℚ)<height d := by exact_mod_cast (show 0<height d by omega)
  have npos : (0:ℚ)<D.n := Nat.cast_pos.mpr np
  have h1 : (1:ℚ)≤height d := by exact_mod_cast (show 1≤height d by omega)
  have err : 1/((D.n:ℚ)*(height d:ℚ))≤1/(D.n:ℚ) := by
    apply one_div_le_one_div_of_le npos
    simpa using mul_le_mul_of_nonneg_left h1 npos.le
  have leading : (1/(OrdinaryAxis.index d.1 d.2:ℚ))/(height d:ℚ)≤1/10 := by
    rcases eq_or_lt_of_le ht with eq|lt
    · have idx:=PaperOrdinaryBounds.index_two
        (Finset.mem_filter.mp (Finset.mem_toList.mp mem)).2.2 eq.symm
      rw [idx,←eq]
      norm_num
    · have h3 : (3:ℚ)≤height d := by exact_mod_cast (show 3≤height d by omega)
      have idxpos : (0:ℚ)<OrdinaryAxis.index d.1 d.2 := by
        exact_mod_cast (lt_of_lt_of_le (by decide : 0<5)
          (OrdinaryAxis.index_at_least_five _ _ (Finset.mem_filter.mp (Finset.mem_toList.mp mem)).2.2 ht))
      have idxheight : (height d:ℚ)^2≤2*(OrdinaryAxis.index d.1 d.2:ℚ) := by
        exact_mod_cast OrdinaryAxis.index_height d.1 d.2
      have inv : 1/(OrdinaryAxis.index d.1 d.2:ℚ)≤2/(height d:ℚ)^2 := by
        apply (div_le_div_iff₀ idxpos (sq_pos_of_pos hpos)).mpr
        simpa using idxheight
      have cube : (27:ℚ)≤(height d:ℚ)^3 := by
        simpa using pow_le_pow_left₀ (by norm_num : (0:ℚ)≤3) h3 3
      have small : 2/(height d:ℚ)^3≤1/10 := by
        apply (div_le_iff₀ (pow_pos hpos 3)).mpr
        linarith only [cube]
      exact (div_le_div_of_nonneg_right inv hpos.le).trans
        (by convert small using 1; ring)
  have bound:=ordinary_density D np d p hp mem sp
  have algebra : pairCap D d/(height d:ℚ)=
      (1/(OrdinaryAxis.index d.1 d.2:ℚ))/(height d:ℚ)+1/((D.n:ℚ)*(height d:ℚ)) := by
    unfold pairCap; ring
  rw [algebra] at bound
  linarith only [bound,leading,err]

theorem denominator_positive (D : Data) (w : LoadWindow D) : 0<denominator D := by
  have n10 : (10:ℚ)≤D.n := by exact_mod_cast w.large
  have bound:=one_div_le_one_div_of_le (by norm_num : (0:ℚ)<10) n10
  unfold denominator
  linarith only [bound]

theorem slot_lower (D : Data) (w : LoadWindow D) (p d : Site)
    (hp : p∈D.sites) (hd : d∈D.model.dirs) (sp : special d=false) (tag : Bool) :
    denominator D≤1-referenceSlot D ⟨p,d,tag⟩ := by
  have one:=(reference_slot_bounds D w p d hp hd sp tag).2
  have two:=ordinary_density_tenth D w.positive d p hp hd sp
  unfold denominator
  linarith only [one,two]

theorem ordinary_fixed_point (D : Data) (w : LoadWindow D) (d p : Site)
    (hp : p∈D.sites) (hd : d∈D.model.dirs) (sp : special d=false) (F : Record Site) :
    D.reference p (.fixed d F)≤D.prefactor/(denominator D)^2 := by
  have r0:=reference_nonnegative D w p hp (.fixed d F)
  have lower (b : Bool):=slot_lower D w p d hp hd sp b
  have denpos:=denominator_positive D w
  have base : (denominator D)^2≤slotBase D.model p d := by
    rw [slotBase,if_neg (by simp [sp]),ordinary_response_exact D w.positive w.window.positiveR p d hp hd sp]
    simpa only [pow_two] using mul_le_mul (lower false) (lower true) denpos.le
      (denpos.le.trans (lower false))
  have paid:=fixed_policy D w p d hp hd F
  have response:=mul_le_mul_of_nonneg_left (ordinary_response_unit D w d p sp F) w.prefactor.1
  apply (le_div_iff₀ (pow_pos denpos 2)).mpr
  exact (mul_le_mul_of_nonneg_left base r0).trans (paid.trans (by simpa using response))

theorem ordinary_line (D : Data) (w : LoadWindow D) (d p : Site)
    (hd : d∈D.model.dirs) (sp : special d=false) (F : Record Site) :
    D.lineReference d p F≤
      D.prefactor*(1/(height d:ℚ)+1/(D.n:ℚ))/(denominator D)^2 := by
  let L:=D.model.line d p
  have denpos:=denominator_positive D w
  have npos : (0:ℚ)<D.n := Nat.cast_pos.mpr w.positive
  have hpos : (0:ℚ)<height d := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) (ordinary_height d hd sp))
  have each (x) (hx : x∈L.toFinset) := ordinary_fixed_point D w d x
    (List.mem_filter.mp (List.mem_toFinset.mp hx)).1 hd sp F
  have bound:=Finset.sum_le_sum each
  rw [Finset.sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup (model_line_nodup D d p)] at bound
  rw [line_reference_sum]
  have length : (L.length:ℚ)≤(D.n:ℚ)/(height d:ℚ)+1 := by
    have raw : (L.length:ℚ)*(height d:ℚ)≤D.n+height d := by exact_mod_cast line_length_height D d p hd
    exact ((le_div_iff₀ hpos).mpr raw).trans_eq (by field_simp)
  have length' : (L.length:ℚ)/(D.n:ℚ)≤1/(height d:ℚ)+1/(D.n:ℚ) := by
    have b:=div_le_div_of_nonneg_right length npos.le
    convert b using 1; field_simp
  have normalized:=div_le_div_of_nonneg_right bound npos.le
  have final:=mul_le_mul_of_nonneg_right length' (div_nonneg w.prefactor.1 (sq_nonneg (denominator D)))
  calc
    _ ≤ (L.length:ℚ)*(D.prefactor/(denominator D)^2)/(D.n:ℚ) := normalized
    _ = ((L.length:ℚ)/(D.n:ℚ))*(D.prefactor/(denominator D)^2) := by ring
    _ ≤ (1/(height d:ℚ)+1/(D.n:ℚ))*(D.prefactor/(denominator D)^2) := final
    _ = _ := by ring

theorem ordinary_partner (D : Data) (w : LoadWindow D) (d p : Site)
    (hp : p∈D.sites) (hd : d∈D.model.dirs) (sp : special d=false) (tag : Bool) (u : Site) :
    D.reference p (.partner d tag u)*denominator D≤D.prefactor := by
  let g b:=1-referenceSlot D ⟨p,d,b⟩
  have other : 0<g (!tag) := (denominator_positive D w).trans_le (slot_lower D w p d hp hd sp (!tag))
  have c:=partnered_policy D w p d hp hd tag u
  rw [slotBase,if_neg (by simp [sp]),ordinary_response_exact D w.positive w.window.positiveR p d hp hd sp,
    forced_ordinary_exact D w d p hp hd sp] at c
  have eq : g false*g true=g tag*g (!tag) := by cases tag <;> simp [mul_comm]
  change D.reference p (.partner d tag u)*(g false*g true)≤D.prefactor*g (!tag) at c
  rw [eq,←mul_assoc] at c
  have paid:=le_of_mul_le_mul_right c other
  exact (mul_le_mul_of_nonneg_left (slot_lower D w p d hp hd sp tag)
    (reference_nonnegative D w p hp _)).trans paid

theorem ordinary_axis (D : Data) (w : LoadWindow D) (i : SecondGraph.Dir (R D.n)) (s : ℤ)
    (sp : special (direction (R D.n) i)=false) :
    let d:=direction (R D.n) i
    D.axisReference d (commonAxis i s)≤D.prefactor*(D.α+D.β)*pairCap D d/denominator D := by
  intro d
  let P:=reflectedPairs D.sites.toFinset (aligned d) (commonAxis i s)
  have hd : d∈D.model.dirs := List.get_mem ..
  have each (z) (hz : z∈P) : D.referenceWeight d z*denominator D≤D.prefactor*(D.α+D.β) := by
    have hp:=List.mem_toFinset.mp ((mem_pairs ..).mp hz).1
    have one:=mul_le_mul_of_nonneg_left (ordinary_partner D w d z.1 hp hd sp false z.2) w.first.1
    have two:=mul_le_mul_of_nonneg_left (ordinary_partner D w d z.1 hp hd sp true z.2) w.second.1
    dsimp only [Data.referenceWeight]
    nlinarith only [one,two]
  have sum:=Finset.sum_le_sum each
  rw [←Finset.sum_mul,Finset.sum_const,nsmul_eq_mul] at sum
  let X:=reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (R D.n)) (commonAxis i s)
  have sub : P⊆X := by
    intro z hz
    obtain ⟨p,q,ne,al,ax⟩:=(mem_pairs ..).mp hz
    exact (mem_pairs ..).mpr ⟨p,q,ne,List.any_eq_true.mpr ⟨point d,List.mem_map.mpr ⟨d,hd,rfl⟩,al⟩,ax⟩
  have card : (P.card:ℚ)≤X.card := by exact_mod_cast Finset.card_le_card sub
  have factor0 : 0≤D.prefactor*(D.α+D.β) := mul_nonneg w.prefactor.1 (add_nonneg w.first.1 w.second.1)
  have bound:=pair_density D w.positive i s sp
  have denpos:=denominator_positive D w
  rw [axis_reference_sum]
  apply (le_div_iff₀ denpos).mpr
  have normalized:=div_le_div_of_nonneg_right sum (sq_nonneg (D.n:ℚ))
  have cardbound:=mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right card (sq_nonneg (D.n:ℚ))) factor0
  have final:=mul_le_mul_of_nonneg_left bound factor0
  change D.prefactor*(D.α+D.β)*((X.card:ℚ)/(D.n:ℚ)^2)≤_ at final
  change _≤D.prefactor*(D.α+D.β)*pairCap D d
  convert normalized.trans (by convert cardbound.trans (by convert final using 1; ring) using 1; ring) using 1; ring

theorem ideal_line_sum (D : Data) (w : LoadWindow D) (d p : Site) (F : Record Site)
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


theorem special_line (D : Data) (w : LoadWindow D) (d p : Site)
    (hd : d∈D.model.dirs) (sp : special d=true) (F : Record Site)
    (sf : supportedRecord (D.sites.toFinset.filter (fun x=>aligned d p x=true)) F) :
    D.lineReference d p F≤D.prefactor*((D.model.line d p).length:ℚ)/D.n := by
  have each (x) (hx : x∈(D.model.line d p).toFinset) :
      D.reference x (.fixed d F)≤D.prefactor*response (D.model.K d x) F := by
    have hp:=(List.mem_filter.mp (List.mem_toFinset.mp hx)).1
    have paid:=fixed_policy D w x d hp hd F
    have upper:=(unforced_bounds D w.width w.trial d x sp hp F).2.1
    have scaled:=mul_le_mul_of_nonneg_left upper w.prefactor.1
    simp only [slotBase,sp,if_true,mul_one] at paid
    exact paid.trans scaled
  have sum:=Finset.sum_le_sum each
  rw [←Finset.mul_sum,ideal_line_sum D w d p F sf] at sum
  rw [line_reference_sum]
  exact div_le_div_of_nonneg_right sum (Nat.cast_nonneg D.n)

theorem special_axis (D : Data) (w : LoadWindow D) (i : SecondGraph.Dir (R D.n)) (s : ℤ)
    (sp : special (direction (R D.n) i)=true) :
    let d:=direction (R D.n) i
    let a:=commonAxis i s
    D.axisReference d a≤D.prefactor*D.model.compensate a*D.projected a := by
  intro d a
  let P:=reflectedPairs D.sites.toFinset (aligned d) a
  have hd : d∈D.model.dirs := List.get_mem ..
  have kp:=(model_special_order D w.window.positiveR).mem_iff.mp (List.mem_filter.mpr ⟨hd,sp⟩)
  obtain ⟨e,_,de⟩:=List.mem_map.mp kp
  have eq : point d=dir e := (congrArg point de).symm
  let f (z : Chord):=D.partnerDensity (point d) (point z.1) (point z.2)
  let C:=D.model.compensate a
  have cn : 0≤C := compensation_nonnegative D w a
  have each (z) (hz : z∈P) : D.referenceWeight d z≤(D.prefactor*C)*f z := by
    obtain ⟨hp,hu,off,al,ax⟩:=(mem_pairs ..).mp hz
    have mem : z.2∈D.model.line d z.1 := List.mem_filter.mpr ⟨List.mem_toFinset.mp hu,al⟩
    have t:=partner_intensity D w.width d z.1 sp mem
    have one:=special_partner_le D w d z.1 (List.mem_toFinset.mp hp) hd sp false z.2 off.symm
    have two:=special_partner_le D w d z.1 (List.mem_toFinset.mp hp) hd sp true z.2 off.symm
    dsimp only at one two
    simp only [Bool.false_eq_true,if_false,if_true] at one two
    rw [ax] at one two
    dsimp only at t
    change _=f z at t
    rw [←t]
    dsimp only [Data.referenceWeight,C]
    nlinarith only [mul_le_mul_of_nonneg_left one w.first.1,mul_le_mul_of_nonneg_left two w.second.1]
  have sum:=Finset.sum_le_sum each
  rw [←Finset.mul_sum] at sum
  have normalized:=div_le_div_of_nonneg_right sum (sq_nonneg (D.n:ℚ))
  have bound:=mul_le_mul_of_nonneg_left (chord_projection D w i s e eq) (mul_nonneg w.prefactor.1 cn)
  rw [axis_reference_sum]
  change _≤D.prefactor*C*D.projected a
  rw [mul_div_assoc] at normalized
  exact normalized.trans bound

end
end NoFourCircle.HostLiteralLoadBounds
