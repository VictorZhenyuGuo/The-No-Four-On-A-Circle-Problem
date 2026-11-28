import NoFourOnACircleV3_3_HostOtherTableLoss
import NoFourOnACircleV3_3_HostFrozenPairIntegral

/-! # A common coefficient bound for both one- and two-root frozen independent trials -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000
set_option maxHeartbeats 1000000

theorem one_norm_policy {c n host p q U V} (E : HostPopulation.Construction c n host) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (window : MomentPaperWindow E)
    (F : @Table (R n) n host p q U V) (b : Direction) (x : Site) (board : x∈grid n) (xh : point x∈host) (term : Index (R n)→Option Bool) :
    |(2*(HostTransfer.modelData E).model.G x)⁻¹*policyProduct (HostTransfer.modelData E).model F x (indexes (R n) (keepForced b)) term|≤2^512*(9*E.H)^5:=by
  rw [abs_mul]
  exact mul_le_mul (HostThird.model_denominator (HostTransfer.modelData E) E.window E.positive window.first window.second x ((HostThird.mem_sites _ _).mpr ⟨grid_point board,xh⟩)) (kept_policy_bound E lw window F b x term) (abs_nonneg _) (by positivity)

theorem one_cap_le {H : ℚ} (hw : 2<H) : 2^512*(9*H)^5≤outerRootCap H:=by
  let D:=(2:ℚ)^512*(9*H)^5
  have base : (1:ℚ)≤D:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith only [hw]))
  calc
    _ ≤ D*D := (le_mul_of_one_le_right (zero_le_one.trans base) base)
    _ = _ :=by dsimp only [D,outerRootCap];rw [mul_mul_mul_comm,sq,show (10:ℕ)=5+5 from rfl,pow_add]

theorem single_raw_bound {c n host p q U V} (E : HostPopulation.Construction c n host) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (window : MomentPaperWindow E)
    (F : @Table (R n) n host p q U V) (b : Direction) (x : Site) (board : x∈grid n) (xh : point x∈host) (term : Index (R n)→Option Bool)
    (T : List (Selector (R n))) :
    |(2*(HostTransfer.modelData E).model.G x)⁻¹*(policyProduct (HostTransfer.modelData E).model F x (indexes (R n) (keepForced b)) term*(T.map (hitValue (HostTransfer.modelData E).model F)).prod)|≤outerRootCap E.H:=by
  rw [←mul_assoc,abs_mul]
  exact (mul_le_mul (one_norm_policy E lw window F b x board xh term) (hits_contractive (HostTransfer.modelData E).model F (show ∀a,0≤(HostTransfer.modelData E).model.occupancy a ∧ (HostTransfer.modelData E).model.occupancy a≤1 from window.trial) T) (abs_nonneg _) (by positivity [E.width])).trans ((mul_one _).le.trans (one_cap_le E.width))

theorem dual_raw_bound {c n host p q U V} (E : HostPopulation.Construction c n host) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (window : MomentPaperWindow E)
    (F : @Table (R n) n host p q U V) (b : Direction) (pg : p∈grid n) (qg : q∈grid n) (ph : point p∈host) (qh : point q∈host)
    (T : List (Selector (R n))) :
    let m:=(HostTransfer.modelData E).model;let D:=indexes (R n) (keepForced b)
    |(2*m.G p)⁻¹*(2*m.G q)⁻¹*(policyProduct m F p D (fun _=>none)*policyProduct m F q D (fun _=>none)*(T.map (hitValue m F)).prod)|≤outerRootCap E.H:=by
  intro m D
  rw [←mul_assoc ((2*m.G p)⁻¹*(2*m.G q)⁻¹),mul_mul_mul_comm,abs_mul,abs_mul]
  have capL:=one_norm_policy E lw window F b p pg ph (fun _=>none)
  have capR:=one_norm_policy E lw window F b q qg qh (fun _=>none)
  have both:=mul_le_mul capL capR (abs_nonneg _) (by positivity [E.width])
  have total:=mul_le_mul both (hits_contractive m F (show ∀a,0≤m.occupancy a ∧ m.occupancy a≤1 from window.trial) T) (abs_nonneg _) (by positivity [E.width])
  apply total.trans_eq;rw [mul_one,mul_mul_mul_comm,←sq,←pow_add];rfl

theorem weighted_moment_triangle (S : ℝ) (S0 : 0≤S) (a b d : ℚ) (v : ℝ)
    (ab : S*((|a-b|:ℚ):ℝ)≤v) (bd : S*((|b-d|:ℚ):ℝ)≤2*v) : S*((|a-d|:ℚ):ℝ)≤3*v:=by
  have tri:=(Rat.cast_le (K:=ℝ)).mpr (abs_sub_le a b d)
  push_cast only [Rat.cast_add] at tri
  have z:=mul_le_mul_of_nonneg_left tri S0;rw [mul_add] at z
  linarith only [z,ab,bd]

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
