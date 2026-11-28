import NoFourOnACircleV3_3_ConcentrationActual
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Explicit vanishing budgets for concentration and overlap loss -/
namespace NoFourCircle.DeletionConcentration
open Filter PaperScale
open scoped Topology
noncomputable section

theorem cutoff_div_rpow_tendsto {a : ℝ} (ap : 0<a) :
    Tendsto (fun n : ℕ => (R n:ℝ)/(n:ℝ)^a) atTop (𝓝 0) := by
  have loglim := (isLittleO_log_rpow_atTop ap).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have upper (n : ℕ) : (R n:ℝ)/(n:ℝ)^a ≤ (Real.log (n:ℝ)/(n:ℝ)^a)/100000 := by
    have lp : 0≤Real.log (n:ℝ) := by
      by_cases nz : n=0
      · simp [nz]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz)
    have fl : (R n:ℝ)≤Real.log (n:ℝ)/100000 := Nat.floor_le (by positivity)
    exact (div_le_div_of_nonneg_right fl (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq (by ring)
  exact squeeze_zero (fun n => by positivity) upper (by simpa using loglim.div_const 100000)

theorem log2_div_rpow_tendsto {a : ℝ} (ap : 0<a) :
    Tendsto (fun n : ℕ => ((n.log2:ℝ)+1)/(n:ℝ)^a) atTop (𝓝 0) := by
  have loglim := (isLittleO_log_rpow_atTop ap).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have invlim : Tendsto (fun n : ℕ => 1/(n:ℝ)^a) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop ap).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have upper (n : ℕ) : ((n.log2:ℝ)+1)/(n:ℝ)^a ≤
      (Real.log (n:ℝ)/(n:ℝ)^a)/Real.log 2+1/(n:ℝ)^a := by
    have logbound := Real.log2_le_logb n
    rw [Real.logb] at logbound
    calc
      _ ≤ (Real.log (n:ℝ)/Real.log 2+1)/(n:ℝ)^a :=
        div_le_div_of_nonneg_right (add_le_add logbound (le_refl 1))
          (Real.rpow_nonneg (Nat.cast_nonneg n) a)
      _ = _ := by ring
  apply squeeze_zero (fun n => by positivity) upper
  simpa using (loglim.div_const (Real.log 2)).add invlim

theorem cutoff_reciprocal_tendsto :
    Tendsto (fun n : ℕ => 1/(R n:ℝ)) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp PaperConstants.rank_tendsto)

/-- A numerical upper budget for the normalized centered second moment. -/
def varianceLimitError (n : ℕ) : ℝ :=
  32*geometricMass n*((R n:ℝ)/(n:ℝ)) + 11962368/(n:ℝ) +
    2097152*geometricMass n*((R n:ℝ)/(n:ℝ)^(999/1000:ℝ)) +
    768*(geometricMass n)^2*(n:ℝ)^(-(399/1000):ℝ) +
    1024*geometricMass n/(n:ℝ)^(999/1000:ℝ)

/-- A numerical upper budget for the expected normalized overlap loss. -/
def overlapLimitError (n : ℕ) : ℝ :=
  11962368/(R n:ℝ) +
    1048576*geometricMass n*(((n.log2:ℝ)+1)/(n:ℝ)^(999/1000:ℝ))

theorem varianceLimitError_tendsto : Tendsto varianceLimitError atTop (𝓝 0) := by
  have reciprocal : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have invpow : Tendsto (fun n : ℕ => 1/(n:ℝ)^(999/1000:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<999/1000)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have negpow := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<399/1000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have whole := ((((geometricMass_tendsto.const_mul 32).mul PaperConstants.rank_div_tendsto).add
    (reciprocal.const_mul 11962368)).add
    ((geometricMass_tendsto.const_mul 2097152).mul (cutoff_div_rpow_tendsto (by norm_num : (0:ℝ)<999/1000)))).add
    (((geometricMass_tendsto.pow 2).const_mul 768).mul negpow)
  have whole' := whole.add ((geometricMass_tendsto.const_mul 1024).mul invpow)
  change Tendsto (fun n => varianceLimitError n) atTop (𝓝 0)
  simpa [varianceLimitError,div_eq_mul_inv] using whole'

theorem overlapLimitError_tendsto : Tendsto overlapLimitError atTop (𝓝 0) := by
  have whole := (cutoff_reciprocal_tendsto.const_mul 11962368).add
    ((geometricMass_tendsto.const_mul 1048576).mul
      (log2_div_rpow_tendsto (by norm_num : (0:ℝ)<999/1000)))
  change Tendsto (fun n => overlapLimitError n) atTop (𝓝 0)
  simpa [overlapLimitError,div_eq_mul_inv] using whole

end
end NoFourCircle.DeletionConcentration
