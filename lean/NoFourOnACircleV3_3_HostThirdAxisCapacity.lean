import NoFourOnACircleV3_3_HostThirdAxisProjection

/-! # Bisector capacities for the actual dense-host reference -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open ThirdLayer.SquareReference FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale SpecialRanks HostKernel HostAxisMass PaperPattern.Rejection
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

private theorem ordinary_cap_scalar (D : Data) (w : LoadWindow D) (d : Direction)
    (hd : d∈D.model.dirs) (sp : special d=false) :
    0<1-ordinaryPairCap D d/(height d:ℚ) ∧
      2*ordinaryPairCap D d≤(min 1 (8/(height d:ℚ)^2)+4/(D.n:ℚ))*(1-ordinaryPairCap D d/(height d:ℚ)) := by
  let h : ℚ:=height d
  let k : ℚ:=ReflectionCount.norm (point d)
  let x : ℚ:=2/k
  let e : ℚ:=1/D.n
  let Q:=ordinaryPairCap D d
  let M : ℚ:=min 1 (8/h^2)
  let L : ℚ:=1-Q/h
  have h2 : 2≤h := by dsimp only [h];exact_mod_cast ordinary_height d hd sp
  have hp : 0<h := by linarith only [h2]
  have k5 : 5≤k := by dsimp only [k];exact_mod_cast ordinary_norm_five d hd sp
  have kp : 0<k := by linarith only [k5]
  have hp2 : 0<h^2 := sq_pos_of_pos hp
  have hk : h^2≤k := by
    have natural : (height d)^2≤ReflectionCount.norm (point d) := by
      dsimp [height,ReflectionCount.norm,point]
      rcases le_total d.1.natAbs d.2.natAbs with ab | ba
      · rw [max_eq_right ab];omega
      · rw [max_eq_left ba];omega
    dsimp only [h,k]
    exact_mod_cast natural
  have xn : 0≤x := by dsimp only [x];positivity
  have x5 : x≤2/5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) k5
  have xh : x/h≤1/5 := by
    have a:=div_le_div_of_nonneg_right x5 hp.le
    have b:=div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤2/5) (by norm_num : (0:ℚ)<2) h2
    exact a.trans (b.trans_eq (by norm_num))
  have xb : x≤2/h^2 := div_le_div_of_nonneg_left (by norm_num) hp2 hk
  have first : 2*x≤1*(1-x/h) := by linarith only [x5,xh]
  have second : 2*x≤(8/h^2)*(1-x/h) := by
    have keep:=mul_le_mul_of_nonneg_left (show (1/2:ℚ)≤1-x/h by linarith only [xh])
      (show 0≤8/h^2 by positivity)
    linarith only [xb,keep,show (8/h^2)*(1/2)=2*(2/h^2) by ring]
  have ideal : 2*x≤M*(1-x/h) := by
    dsimp only [M]
    rw [min_mul_of_nonneg _ _ (show 0≤1-x/h by linarith only [xh])]
    exact le_min first second
  have Qhalf : Q≤1/2 := ordinary_pair_cap_half D w.large d hd sp
  have qh : Q/h≤1/4 :=
    (div_le_div_of_nonneg_right Qhalf hp.le).trans
      ((div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤1/2) (by norm_num : (0:ℚ)<2) h2).trans_eq (by norm_num))
  have Ll : 3/4≤L := by dsimp only [L];linarith only [qh]
  have mn : 0≤M := le_min zero_le_one (by positivity)
  have m1 : M≤1 := min_le_left ..
  have mh : M/h≤1/2 :=
    (div_le_div_of_nonneg_right m1 hp.le).trans
      ((div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℚ)<2) h2).trans_eq (by norm_num))
  have en : 0≤e := by dsimp only [e];positivity
  have paid:=mul_le_mul_of_nonneg_left Ll (show 0≤4*e by positivity)
  have lost:=mul_le_mul_of_nonneg_left mh en
  have eq : (M+4*e)*L=M*(1-x/h)+4*e*L-e*(M/h) := by
    dsimp only [L,Q,ordinaryPairCap,x,k,e,h]
    ring
  refine ⟨by change 0<L;linarith only [Ll],?_⟩
  change 2*Q≤(M+4/(D.n:ℚ))*L
  have e4 : 4/(D.n:ℚ)=4*e := by dsimp only [e];ring
  rw [e4,eq]
  have qeq : Q=x+e := rfl
  rw [qeq]
  linarith only [ideal,paid,lost,en]

/-- Every physical bisector satisfies the paper's quota with an explicit
boundary error, including the dense prefactor in the reference weights. -/
theorem axis_capacity (D : Data) (w : LoadWindow D) (i : SecondGraph.Dir (R D.n)) (s : ℤ) :
    let b:=direction (R D.n) i
    D.axisReference b (commonAxis i s)≤min 1 (8/(height b:ℚ)^2)+4/(D.n:ℚ) := by
  intro b
  let a:=commonAxis i s
  let P:=reflectedPairs D.sites.toFinset (aligned b) a
  have hd : b∈D.model.dirs := List.get_mem ..
  rw [axis_reference_sum]
  change (∑z∈P,D.referenceWeight b z)/(D.n:ℚ)^2≤_
  cases sp:special b with
  | false=>
    let L:=1-ordinaryPairCap D b/(height b:ℚ)
    have each (z) (hz : z∈P) : D.referenceWeight b z*L≤2 := by
      have hp:=List.mem_toFinset.mp ((mem_pairs ..).mp hz).1
      have u:=mul_le_mul_of_nonneg_left (ordinary_partner_paid D w b z.1 hp hd sp false z.2) w.first.1
      have v:=mul_le_mul_of_nonneg_left (ordinary_partner_paid D w b z.1 hp hd sp true z.2) w.second.1
      dsimp only [Data.referenceWeight]
      nlinarith only [u,v,w.first.2,w.second.2]
    have mass:=Finset.sum_le_sum each
    rw [←Finset.sum_mul,Finset.sum_const,nsmul_eq_mul] at mass
    let X:=reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (R D.n)) a
    have sub : P⊆X := by
      intro z hz
      obtain ⟨p,q,ne,al,ax⟩ := (mem_pairs ..).mp hz
      exact (mem_pairs ..).mpr ⟨p,q,ne,List.any_eq_true.mpr ⟨point b,List.mem_map.mpr ⟨b,hd,rfl⟩,al⟩,ax⟩
    have size : (P.card:ℚ)≤X.card := by exact_mod_cast Finset.card_le_card sub
    have cap:=ordinary_pair_cap D w.positive i s sp
    have raw : ((∑z∈P,D.referenceWeight b z)/(D.n:ℚ)^2)*L≤2*ordinaryPairCap D b := by
      have a:=div_le_div_of_nonneg_right mass (sq_nonneg (D.n:ℚ))
      have c:=div_le_div_of_nonneg_right (show (P.card:ℚ)*2≤X.card*2 by linarith only [size]) (sq_nonneg (D.n:ℚ))
      have bound:=mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℚ)≤2)
      change 2*((X.card:ℚ)/(D.n:ℚ)^2)≤_ at bound
      have eq1 : (∑z∈P,D.referenceWeight b z)*L/(D.n:ℚ)^2=((∑z∈P,D.referenceWeight b z)/(D.n:ℚ)^2)*L := by ring
      have eq2 : (X.card:ℚ)*2/(D.n:ℚ)^2=2*((X.card:ℚ)/(D.n:ℚ)^2) := by ring
      exact (eq1 ▸ a).trans (c.trans (eq2 ▸ bound))
    have scalar:=ordinary_cap_scalar D w b hd sp
    exact le_of_mul_le_mul_right (raw.trans scalar.2) scalar.1
  | true=>
    have kp := (model_special_order D w.window.positiveR).mem_iff.mp (List.mem_filter.mpr ⟨hd,sp⟩)
    obtain ⟨e,_,be⟩ := List.mem_map.mp kp
    have eq : point b=dir e := (congrArg point be).symm
    let f (z : Chord):=D.partnerDensity (point b) (point z.1) (point z.2)
    let C:=D.model.compensate a
    have cn : 0≤C := compensation_nonnegative D w a
    have each (z) (hz : z∈P) : D.referenceWeight b z≤(D.prefactor*C)*f z := by
      obtain ⟨hp,hu,off,al,ax⟩ := (mem_pairs ..).mp hz
      have mem : z.2∈D.model.line b z.1 := List.mem_filter.mpr ⟨List.mem_toFinset.mp hu,al⟩
      have t:=partner_intensity D w.width b z.1 sp mem
      have f0:=special_partner_le D w b z.1 (List.mem_toFinset.mp hp) hd sp false z.2 off.symm
      have f1:=special_partner_le D w b z.1 (List.mem_toFinset.mp hp) hd sp true z.2 off.symm
      dsimp only at f0 f1
      simp only [Bool.false_eq_true,if_false,if_true] at f0 f1
      rw [ax] at f0 f1
      dsimp only at t
      change _=f z at t
      rw [←t]
      dsimp only [Data.referenceWeight,C]
      nlinarith only [mul_le_mul_of_nonneg_left f0 w.first.1,mul_le_mul_of_nonneg_left f1 w.second.1]
    have item:=Finset.sum_le_sum each
    rw [←Finset.mul_sum] at item
    have scaled:=div_le_div_of_nonneg_right item (sq_nonneg (D.n:ℚ))
    have bound:=mul_le_mul_of_nonneg_left (chord_projection D w i s e eq) (mul_nonneg w.prefactor.1 cn)
    have endcap:=projected_compensation_cap D w a
    have h1 : height b=1 := of_decide_eq_true sp
    rw [h1]
    norm_num
    change (D.prefactor*C)*((∑z∈P,f z)/(D.n:ℚ)^2)≤(D.prefactor*C)*D.projected a at bound
    rw [mul_div_assoc] at scaled
    have err : 0≤4/(D.n:ℚ) := by positivity
    change C*(D.prefactor*D.projected a)≤1 at endcap
    nlinarith only [scaled,bound,endcap,err]

end
end NoFourCircle.HostThird
