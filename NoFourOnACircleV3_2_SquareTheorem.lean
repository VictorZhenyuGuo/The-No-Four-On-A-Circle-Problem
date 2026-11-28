import NoFourOnACircleV3_2_ThreeLayerTheorem
import NoFourOnACircleV3_2_DeletionBudget
import NoFourOnACircleV3_2_WeakAsymmetricBudget
import NoFourOnACircleV3_2_NaturalRate

/-! # The square theorem from the three physical layers

The external input to the rate and limit is the diameter counting lemma of
Ghosal, Goenka and Keevash (published Lemma 4.1). The finite construction and the
bound displaying the asymmetric family use no external counting assumption. -/
namespace NoFourCircle.SquareDeletion
open ThirdLayer ThirdLayer.ThirdSpread ThirdLayer.SquareReference ThirdLayer.MergedRootLines
open ThirdGraph PaperScale TwoColourPopulation Filter BandwidthImplementation
noncomputable section
open scoped Topology
set_option maxHeartbeats 1300000

private theorem merge_loss (m r d a : ℚ) (h : a≤m/r) :
    d*m/r+a≤(d+1)*m/r:=by
  calc
    _≤d*m/r+m/r:=add_le_add le_rfl h
    _=(d+1)*m/r:=by ring

/-- The entire separation of the three-layer size, light obstructions and genuinely
asymmetric four-sets holds on a single physical experiment at each large n. -/
theorem physical_experiments : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∃(E : Construction c n) (exp : Alteration.FiniteExperiment (squarePoints n)),
      (n:ℚ)*(5/2-12800/(R n:ℚ))≤Alteration.expectedSize exp.trials ∧
      Alteration.expectedObstructions exp.trials≤deleteCap*n/(R n:ℚ)+
        (asymmetric n).card*(coarseQuartetCap*E.H^16/(n:ℚ)^4):=by
  obtain ⟨c,cp,data⟩:=three_layer_theorem
  refine ⟨c,cp,?_⟩
  filter_upwards [data,rank_twenty,eventual_omissions cp,paper_power_room cp] with n datum rank small room
  obtain ⟨E,w,ds,_,law,_,_,_,size⟩:=datum
  refine ⟨E,actualExperiment E w ds,?_,finite_deletion E w ds law rank (small E w.width) (room E w.width)⟩
  rw [actual_size];exact size

/-- An unconditional bound on F with the unestimated arithmetic remainder shown. -/
theorem square_with_geometric_remainder : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,∃E : Construction c n,
    (n:ℚ)*(5/2-12800/(R n:ℚ))-deleteCap*n/(R n:ℚ)-
       (asymmetric n).card*(coarseQuartetCap*E.H^16/(n:ℚ)^4)≤(F n:ℚ):=by
  obtain ⟨c,cp,data⟩:=physical_experiments
  refine ⟨c,cp,?_⟩;filter_upwards [data] with n h
  obtain ⟨E,exp,size,loss⟩:=h
  have max:=Alteration.finite_experiment_bound exp
  change Alteration.expectedSize exp.trials-Alteration.expectedObstructions exp.trials≤(F n:ℚ) at max
  exact ⟨E,by linarith only [size,loss,max]⟩

/-- Expected size and expected deletions of the actual sampler. Any fixed power
saving for asymmetric cyclic four-sets suffices. -/
theorem physical_rates (counting : squarePowerSaving) : ∀ᶠ n : ℕ in atTop,
    ∃exp : Alteration.FiniteExperiment (squarePoints n),
      (n:ℚ)*(5/2-12800/(R n:ℚ))≤Alteration.expectedSize exp.trials ∧
      Alteration.expectedObstructions exp.trials≤(deleteCap+1)*n/(R n:ℚ):=by
  obtain ⟨c,cp,data⟩:=physical_experiments
  filter_upwards [data,weak_asymmetric_budget counting cp coarseQuartetCap scalar_caps.2.1] with n trials pay
  obtain ⟨E,exp,size,loss⟩:=trials
  refine ⟨exp,size,loss.trans ?_⟩
  have h : (asymmetric n).card*(coarseQuartetCap*E.H^16/(n:ℚ)^4)≤n/(R n:ℚ):=by
    convert pay E using 1;ring
  exact merge_loss n (R n) deleteCap _ h

/-- The explicit error coefficient after removing the floor from the cutoff. -/
def rateConstant : ℝ:=200000*((12801+deleteCap:ℚ):ℝ)

/-- Direct proof from the deletion experiment and the row bound. -/
theorem power_saving_square_rate (counting : squarePowerSaving) : ∀ᶠ n : ℕ in atTop,
    5*(n:ℝ)/2-rateConstant*n/Real.log n≤F n ∧ F n≤(5*n-3)/2:=by
  have raw : ∀ᶠ n : ℕ in atTop,5*(n:ℝ)/2-((12801+deleteCap:ℚ):ℝ)*n/(R n:ℝ)≤(F n:ℝ):=by
    filter_upwards [physical_rates counting] with n h
    obtain ⟨exp,size,loss⟩:=h
    have alt:=Alteration.finite_experiment_bound exp
    change Alteration.expectedSize exp.trials-Alteration.expectedObstructions exp.trials≤(F n:ℚ) at alt
    have rawQ : 5*(n:ℚ)/2-(12801+deleteCap)*n/(R n:ℚ)≤(F n:ℚ):=by
      calc
        _=(n:ℚ)*(5/2-12800/(R n:ℚ))-(deleteCap+1)*n/(R n:ℚ):=by ring
        _≤_ := (sub_le_sub size loss).trans alt
    have lifted:=(Rat.cast_le (K:=ℝ)).mpr rawQ
    push_cast at lifted ⊢
    exact lifted
  filter_upwards [natural_rate (by linarith only [scalar_caps.2.2]) raw,eventually_ge_atTop 2] with n h n2
  exact ⟨h,SquareAsymptotics.exact_upper n2⟩

/-- Manuscript Theorem 1.1 with a single published geometric input. -/
theorem paper_square_rate (counting : diameterEstimate) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,
      5*(n:ℝ)/2-C*n/Real.log n≤F n ∧ F n≤(5*n-3)/2:=by
  refine ⟨rateConstant,?_,power_saving_square_rate (square_saving_of_diameter counting)⟩
  unfold rateConstant
  exact mul_nonneg (by norm_num) (by exact_mod_cast (show (0:ℚ)≤12801+deleteCap by linarith only [scalar_caps.2.2]))

theorem power_saving_square_limit (counting : squarePowerSaving) :
    Tendsto (fun n : ℕ=>(F n:ℝ)/n) atTop (𝓝 (5/2 : ℝ)):=by
  apply limit_from_rate (C:=rateConstant)
  filter_upwards [power_saving_square_rate counting,eventually_ge_atTop 2] with n h n2
  refine ⟨h.1,?_⟩
  have up:=thiele_upper n2
  have nh : 2*F n≤5*n:=by omega
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast (show F n*2≤5*n by omega))

theorem paper_square_limit (counting : diameterEstimate) :
    Tendsto (fun n : ℕ=>(F n:ℝ)/n) atTop (𝓝 (5/2 : ℝ)):=
  power_saving_square_limit (square_saving_of_diameter counting)

end
end NoFourCircle.SquareDeletion
