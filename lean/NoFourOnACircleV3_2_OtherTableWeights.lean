import NoFourOnACircleV3_2_OtherTableLoss
import NoFourOnACircleV3_2_FrozenPairIntegral

/-! # A common coefficient bound for both one- and two-root frozen independent trials -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine FrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

theorem one_norm_policy {c n p q U V} (E : Construction c n) (window : MomentPaperWindow E)
    (F : @Table (R n) n p q U V) (b : Direction) (x : Site) (board : x∈grid n) (term : Index (R n)→Option Bool) :
    |(2*(model E).G x)⁻¹*policyProduct (model E) F x (indexes (R n) (keepForced b)) term|≤2^512*(9*E.H)^5:=by
  rw [abs_mul]
  exact mul_le_mul (square_denominator E window.first window.second x board) (kept_policy_bound E window F b x term) (abs_nonneg _) (by positivity)

theorem one_cap_le {H : ℚ} (hw : 2<H) : 2^512*(9*H)^5≤outerRootCap H:=by
  let D:=(2:ℚ)^512*(9*H)^5
  have base : (1:ℚ)≤D:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith only [hw]))
  calc
    _ ≤ D*D := (le_mul_of_one_le_right (zero_le_one.trans base) base)
    _ = _ :=by dsimp only [D,outerRootCap];rw [mul_mul_mul_comm,sq,show (10:ℕ)=5+5 from rfl,pow_add]

theorem single_raw_bound {c n p q U V} (E : Construction c n) (window : MomentPaperWindow E)
    (F : @Table (R n) n p q U V) (b : Direction) (x : Site) (board : x∈grid n) (term : Index (R n)→Option Bool)
    (T : List (Selector (R n))) :
    |(2*(model E).G x)⁻¹*(policyProduct (model E) F x (indexes (R n) (keepForced b)) term*(T.map (hitValue (model E) F)).prod)|≤outerRootCap E.H:=by
  rw [←mul_assoc,abs_mul]
  exact (mul_le_mul (one_norm_policy E window F b x board term) (hits_contractive _ F window.trial T) (abs_nonneg _) (by positivity [E.width])).trans ((mul_one _).le.trans (one_cap_le E.width))

theorem dual_raw_bound {c n p q U V} (E : Construction c n) (window : MomentPaperWindow E)
    (F : @Table (R n) n p q U V) (b : Direction) (pg : p∈grid n) (qg : q∈grid n)
    (T : List (Selector (R n))) :
    let m:=model E;let D:=indexes (R n) (keepForced b)
    |(2*m.G p)⁻¹*(2*m.G q)⁻¹*(policyProduct m F p D (fun _=>none)*policyProduct m F q D (fun _=>none)*(T.map (hitValue m F)).prod)|≤outerRootCap E.H:=by
  intro m D
  rw [←mul_assoc ((2*m.G p)⁻¹*(2*m.G q)⁻¹),mul_mul_mul_comm,abs_mul,abs_mul]
  have capL:=one_norm_policy E window F b p pg (fun _=>none)
  have capR:=one_norm_policy E window F b q qg (fun _=>none)
  have both:=mul_le_mul capL capR (abs_nonneg _) (by positivity [E.width])
  have total:=mul_le_mul both (hits_contractive m F window.trial T) (abs_nonneg _) (by positivity [E.width])
  apply total.trans_eq;rw [mul_one,mul_mul_mul_comm,←sq,←pow_add];rfl

theorem weighted_moment_triangle (S : ℝ) (S0 : 0≤S) (a b d : ℚ) (v : ℝ)
    (ab : S*((|a-b|:ℚ):ℝ)≤v) (bd : S*((|b-d|:ℚ):ℝ)≤2*v) : S*((|a-d|:ℚ):ℝ)≤3*v:=by
  have tri:=(Rat.cast_le (K:=ℝ)).mpr (abs_sub_le a b d)
  push_cast only [Rat.cast_add] at tri
  have z:=mul_le_mul_of_nonneg_left tri S0;rw [mul_add] at z
  linarith only [z,ab,bd]

end
end NoFourCircle.ThirdLayer.MergedRootLines
