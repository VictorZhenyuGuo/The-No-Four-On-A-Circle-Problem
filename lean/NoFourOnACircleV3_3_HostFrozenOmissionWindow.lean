import NoFourOnACircleV3_3_HostFrozenOmissions
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open SecondGraph AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstDirections PaperScale PopulationTransfer BandwidthImplementation SquareReference
noncomputable section
set_option exponentiation.threshold 12000
theorem frozen_omitted_bound {c n host} (E : HostPopulation.Construction c n host) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gate : ∀a,|1-((HostTransfer.modelData E).model).occupancy a|≤1) (hh : 100≤E.H)
    (b : Direction) (hb : b∈((HostTransfer.modelData E).model).dirs) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    frozenActualLoss E b x F+frozenFormalLoss E b x F≤(5*E.H^2600/(n:ℚ))/(n:ℚ)^recordSize F := by
  let H:=E.H
  have h1 : 1≤H:=by linarith only [hh]
  have h0:=zero_le_one.trans h1
  have w0 : 0≤W H:=by unfold W;positivity
  have w1 : 1≤W H:=one_le_pow₀ (by linarith only [h0])
  have w : W H≤H^8 := by
    have x : 1+H≤H^2:=by nlinarith only [hh,sq_nonneg (H-2)]
    exact (pow_le_pow_left₀ (by linarith only [h0]) x 4).trans_eq (pow_mul ..).symm
  have s : recordSize F≤2:=by cases F <;> simp [recordSize]
  have wS : (W H)^recordSize F ≤ H^16:=
    (pow_le_pow_right₀ w1 s).trans ((pow_le_pow_left₀ w0 w 2).trans_eq (pow_mul ..).symm)
  let raw:=(2:ℚ)^512*(9*H)^4
  have raw0 : 0≤raw:=by dsimp [raw];positivity
  have rawCap : raw≤H^520 := by
    have p:=pow_le_pow_left₀ (by norm_num : (0:ℚ)≤2) (by linarith only [hh] : 2≤H) 512
    have x : 9*H≤H^2:=(mul_le_mul_of_nonneg_right (by linarith only [hh] : 9≤H) h0).trans_eq (sq H).symm
    exact (mul_le_mul p (pow_le_pow_left₀ (by positivity) x 4) (by positivity) (pow_nonneg h0 _)).trans_eq (by rw [←pow_mul,←pow_add])
  have raw2:=(pow_le_pow_left₀ raw0 rawCap 2).trans_eq (pow_mul ..).symm
  have H0 :=pow_nonneg h0 2600
  have pnum : 36*raw^2*(W H)^recordSize F≤H^2600 := by
    rw [mul_assoc]
    apply (mul_le_mul (by linarith only [hh] : 36≤H) (mul_le_mul raw2 wS (pow_nonneg w0 _) (pow_nonneg h0 _)) (by positivity) h0).trans
    rw [←pow_add,←pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  have ref0 : 0≤referenceCap H:=by unfold referenceCap;positivity
  have ref : referenceCap H≤H^528 :=
    (by linarith only [ref0] : referenceCap H≤2*referenceCap H).trans (referenceCap_power (by linarith only [hh]))
  have rnum : 9*H*(referenceCap H)^2≤H^2600 := by
    have x : 9*H≤H^2:=(mul_le_mul_of_nonneg_right (by linarith only [hh] : 9≤H) h0).trans_eq (sq H).symm
    apply (mul_le_mul x (pow_le_pow_left₀ ref0 ref 2) (sq_nonneg _) (sq_nonneg _)).trans
    rw [←pow_mul,←pow_add]
    exact pow_le_pow_right₀ h1 (by decide)
  have pc:=frozen_actual_loss E lw α β b hb x F
  have rc:=frozen_formal_loss E lw α β gate b hb x F
  apply (add_le_add pc rc).trans
  rw [←add_div,pow_succ (n:ℚ) (recordSize F)]
  have p : 0≤(n:ℚ)^recordSize F*(n:ℚ):=by positivity
  apply (div_le_div_of_nonneg_right (by linarith only [pnum,rnum,H0] :
      36*raw^2*W H^recordSize F+9*H*referenceCap H^2≤5*H^2600) p).trans_eq
  ring


end
end NoFourCircle.ThirdLayer.HostMergedRootLines
