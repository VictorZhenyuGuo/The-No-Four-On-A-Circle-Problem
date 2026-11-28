import NoFourOnACircleV3_3_ConcentrationRates
import NoFourOnACircleV3_3_CollinearBridge

/-! # Actual light-collinear counts and their leading means -/
namespace NoFourCircle.DeletionConcentration
open Filter TwoColourPopulation PaperScale ThirdLayer.SquareReference ThirdLayer.PopulationTransfer
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable

def lightFamily (n r : ℕ) : Finset (Finset GridPoint) :=
  (SquareDeletion.lightLines n r).image (fun Z => Z.image FirstSource.point)

theorem lightFamily_card {n r} (hr : 1≤r) (rn : r≤n) :
    (lightFamily n r).card = TotientTail.lightCount n r (n-r) := by
  rw [lightFamily,Finset.card_image_of_injective _ (Finset.image_injective FirstSource.point_inj)]
  exact CollinearBridge.lightLines_card hr rn

theorem lightFamily_four {n r} (V : Finset GridPoint) (hv : V∈lightFamily n r) : V.card=4 := by
  obtain ⟨Z,hz,rfl⟩ := Finset.mem_image.mp hv
  rw [Finset.card_image_of_injective _ FirstSource.point_inj]
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hz).1).2

theorem lightFamily_compatible {n r} (V : Finset GridPoint) (hv : V∈lightFamily n r) :
    JointPattern.Grid.compatible n (SecondGeometry.directions r) V := by
  obtain ⟨Z,hz,rfl⟩ := Finset.mem_image.mp hv
  exact CollinearBridge.lightLines_compatible hz

/-- Exact finite mean estimate for the manuscript's light-collinear family,
using precisely the constructed S₁ or S₁ ∪ S₂. -/
theorem light_count_mean_error {c n} (E : Construction c n) (law : PatternLaw E)
    (both : Bool) (rank : 4≤R n) :
    ((|E.population.average (count both (lightFamily n (R n))) -
       meanCenter E both (lightFamily n (R n)) 4|:ℚ):ℝ) ≤
      meanError E both (lightFamily n (R n)) 4 :=
  count_mean_error E law both _ 4 rank lightFamily_four lightFamily_compatible

def geometricMass (n : ℕ) : ℝ := (TotientTail.normalizedCount (R n) n:ℝ)
def collinearConstant : ℝ := 7/(10*Real.pi^2)

theorem geometricMass_nonneg (n : ℕ) : 0≤geometricMass n := by
  unfold geometricMass TotientTail.normalizedCount TotientTail.recip
  push_cast
  positivity

theorem geometricMass_tendsto : Tendsto geometricMass atTop (𝓝 collinearConstant) :=
  PaperConstants.actual_geometric_count_limit

theorem cutoff_le_n {n : ℕ} (hn : 1≤n) : R n≤n := by
  have nr : (1:ℝ)≤n := by exact_mod_cast hn
  have lp : 0≤Real.log (n:ℝ) := Real.log_nonneg nr
  have fl : (R n:ℝ)≤Real.log (n:ℝ)/100000 := Nat.floor_le (by positivity)
  have lg := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le nr)
  exact_mod_cast (show (R n:ℝ)≤n by linarith only [fl,lg,lp,nr])

theorem normalized_center {c n} (E : Construction c n) (both : Bool) :
    (R n:ℝ)/(n:ℝ)*(meanCenter E both (lightFamily n (R n)) 4:ℝ) =
      geometricMass n * (((if both then E.α+E.β else E.α):ℚ):ℝ)^4 := by
  rw [meanCenter,lightFamily_card E.window.positiveR (cutoff_le_n E.positive)]
  unfold geometricMass TotientTail.normalizedCount TotientTail.recip
  push_cast
  ring

theorem normalized_meanError {c n} (E : Construction c n) (both : Bool) :
    (R n:ℝ)/(n:ℝ)*meanError E both (lightFamily n (R n)) 4 =
      geometricMass n * (if both then (16:ℝ) else 1) * envelope n E.H 4 := by
  rw [meanError,lightFamily_card E.window.positiveR (cutoff_le_n E.positive)]
  unfold geometricMass TotientTail.normalizedCount TotientTail.recip
  push_cast
  norm_num only [show (2:ℝ)^4=16 by norm_num]
  ring

/-- A deterministic error bound for the normalized actual first moments. -/
def meanLimitError (n : ℕ) : ℝ :=
  16*|geometricMass n-collinearConstant| + geometricMass n *
    (16*(n:ℝ)^(-(399/1000):ℝ)+896*(n:ℝ)^(-(1/100000):ℝ))

theorem meanLimitError_tendsto : Tendsto meanLimitError atTop (𝓝 0) := by
  have sub := geometricMass_tendsto.sub_const collinearConstant
  have abszero : Tendsto (fun n => |geometricMass n-collinearConstant|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using sub.abs
  have pow1 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<399/1000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have pow2 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/100000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  change Tendsto (fun n => meanLimitError n) atTop (𝓝 0)
  simpa [meanLimitError] using (abszero.const_mul 16).add
    (geometricMass_tendsto.mul ((pow1.const_mul 16).add (pow2.const_mul 896)))

theorem eventually_actual_mean_bound {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∀E : Construction c n, NearUnit E → MomentPaperWindow E → PatternLaw E → ∀both : Bool,
    |(R n:ℝ)/(n:ℝ)*(E.population.average (count both (lightFamily n (R n))):ℝ) -
      (if both then 16 else 1)*collinearConstant| ≤ meanLimitError n := by
  filter_upwards [eventually_envelope cp,PaperConstants.rank_tendsto.eventually_ge_atTop 4] with n env rank
  intro E near w law both
  let m := meanCenter E both (lightFamily n (R n)) 4
  let a : ℝ := (E.population.average (count both (lightFamily n (R n))):ℝ)
  let g : ℝ := (((if both then E.α+E.β else E.α):ℚ):ℝ)^4
  let b : ℝ := if both then 16 else 1
  let D := geometricMass n
  let s : ℝ := (R n:ℝ)/(n:ℝ)
  have D0 : 0≤D := geometricMass_nonneg n
  have s0 : 0≤s := by dsimp [s];positivity
  have b0 : 0≤b := by cases both <;> norm_num [b]
  have b16 : b≤16 := by cases both <;> norm_num [b]
  have first : |s*a-D*g| ≤ D*16*(n:ℝ)^(-(399/1000):ℝ) := by
    have normalized := normalized_center E both
    change s*(m:ℝ)=D*g at normalized
    have err := light_count_mean_error E law both rank
    change ((|E.population.average (count both (lightFamily n (R n)))-m|:ℚ):ℝ)≤_ at err
    rw [Rat.cast_abs,Rat.cast_sub] at err
    calc
      _ = s*|a-(m:ℝ)| := by rw [←normalized,←mul_sub,abs_mul,abs_of_nonneg s0]
      _ ≤ s*meanError E both (lightFamily n (R n)) 4 := mul_le_mul_of_nonneg_left err s0
      _ = D*b*envelope n E.H 4 := normalized_meanError E both
      _ ≤ D*16*(n:ℝ)^(-(399/1000):ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left b16 D0) (env E w 4 (by decide))
          (by unfold envelope;positivity) (by positivity)
  have second : |D*g-D*b| ≤ D*(896*(n:ℝ)^(-(1/100000):ℝ)) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg D0]
    exact mul_le_mul_of_nonneg_left (near_fourth_power E near w both) D0
  have third : |D*b-b*collinearConstant| ≤ 16*|D-collinearConstant| := by
    rw [mul_comm b collinearConstant,←sub_mul,abs_mul,abs_of_nonneg b0]
    exact (mul_le_mul_of_nonneg_left b16 (abs_nonneg _)).trans_eq (mul_comm ..)
  have triangle := (abs_sub_le (s*a) (D*g) (b*collinearConstant)).trans
    (add_le_add (le_refl _) (abs_sub_le (D*g) (D*b) (b*collinearConstant)))
  exact triangle.trans ((add_le_add first (add_le_add second third)).trans_eq (by
    dsimp only [meanLimitError,D];ring))

/-- The manuscript's first-moment constants are achieved by the actual joint
sampler, simultaneously for S₁ and S₁ ∪ S₂. All law and near-unit hypotheses are
discharged here by the proved construction theorem. -/
theorem actual_first_moments : ∃c : ℝ,0<c ∧ ∀ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,
    ∃E : Construction c n, NearUnit E ∧ MomentPaperWindow E ∧ PatternLaw E ∧
      ∀both : Bool,
        |(R n:ℝ)/(n:ℝ)*(E.population.average (count both (lightFamily n (R n))):ℝ) -
          (if both then 16 else 1)*collinearConstant| < ε := by
  obtain ⟨c,cp,actual⟩ := paper_moment_window_near_unit
  refine ⟨c,cp,?_⟩
  intro ε ep
  have small : ∀ᶠ n : ℕ in atTop,meanLimitError n<ε :=
    meanLimitError_tendsto.eventually (gt_mem_nhds ep)
  filter_upwards [actual,eventually_actual_mean_bound cp,small] with n data bound err
  obtain ⟨E,near,w,law,_⟩ := data
  exact ⟨E,near,w,law,fun both => (bound E near w law both).trans_lt err⟩

end
end NoFourCircle.DeletionConcentration
