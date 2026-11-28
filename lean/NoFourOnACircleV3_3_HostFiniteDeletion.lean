import NoFourOnACircleV3_3_HostDeletionBudget
import NoFourOnACircleV3_3_HostActualSpread
import NoFourOnACircleV3_3_HostAsymmetricBudget

/-! # The proved deletion budget for the actual three-layer host population -/
namespace NoFourCircle.HostDeletion
open ThirdLayer ThirdLayer.HostThirdSpread ThirdLayer.HostMergedRootLines
open ThirdLayer.TwoAxisRoots FirstSource PaperScale TwoColourPopulation ThirdGraph Filter BandwidthImplementation
noncomputable section
set_option exponentiation.threshold 2400
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
attribute [local instance] Classical.propDecidable

/-- One universal coefficient covers all non-asymmetric obstructions. -/
def deleteCap : ℚ:=496*HostThirdSpread.ordinaryCap+768*HostThirdSpread.coarseQuartetCap

theorem scalar_caps : 0≤HostThirdSpread.ordinaryCap ∧ 0≤HostThirdSpread.coarseQuartetCap ∧ 0≤deleteCap := by
  have root : (0:ℚ)≤HostThirdSpread.rootCap:=by unfold HostThirdSpread.rootCap;positivity
  have row : (0:ℚ)≤HostThirdSpread.rowBudget:=by unfold HostThirdSpread.rowBudget;positivity
  have mix : (0:ℚ)≤HostThirdSpread.mixedCap:=mul_nonneg (mul_nonneg (by decide) (pow_nonneg root _)) row
  have a : 0≤HostThirdSpread.ordinaryCap:=mul_nonneg (by decide : (0:ℚ)≤16) mix
  have b : 0≤HostThirdSpread.coarseQuartetCap:=by unfold HostThirdSpread.coarseQuartetCap;positivity
  exact ⟨a,b,add_nonneg (mul_nonneg (by decide : (0:ℚ)≤496) a) (mul_nonneg (by decide : (0:ℚ)≤768) b)⟩

variable {c : ℝ} {n : ℕ} {host : Finset GridPoint} (E : HostPopulation.Construction c n host)
  (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
  (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n)

include w in
theorem finite_deletion (law : HostPopulation.PatternLaw E) (rank : 20≤R n)
    (om : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ)) (room : E.H^2600≤(n:ℚ)) :
    Alteration.expectedObstructions (actualExperiment E load degrees).trials≤deleteCap*n/(R n:ℚ)+
      (SquareDeletion.asymmetric n).card*(HostThirdSpread.coarseQuartetCap*E.H^16/(n:ℚ)^4) := by
  exact finite_deletion_from_caps E load degrees HostThirdSpread.ordinaryCap HostThirdSpread.coarseQuartetCap
    scalar_caps.1 scalar_caps.2.1
    (fun Z box size safe=>by simpa only [size] using actual_ordinary_four E w load degrees law rank om Z box size.le safe)
    (actual_coarse_quartet E w load degrees) room

/-- Arithmetic loss is absorbed uniformly in the cutoff error, for every host. -/
theorem eventual_deletion {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∀{host : Finset GridPoint} (E : HostPopulation.Construction c n host)
      (_w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
      (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n),
      HostPopulation.PatternLaw E→20≤R n→
      10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ)→E.H^2600≤(n:ℚ)→
      Alteration.expectedObstructions (actualExperiment E load degrees).trials≤(deleteCap+1)*n/(R n:ℚ) := by
  filter_upwards [weak_asymmetric_budget cp HostThirdSpread.coarseQuartetCap scalar_caps.2.1] with n arith
  intro host E w load degrees law rank om room
  have count:=finite_deletion E w load degrees law rank om room
  have bound:=arith E
  have paid : (SquareDeletion.asymmetric n).card*(HostThirdSpread.coarseQuartetCap*E.H^16/(n:ℚ)^4)≤n/(R n:ℚ) := by
    convert bound using 1; ring
  calc
    _≤deleteCap*n/(R n:ℚ)+n/(R n:ℚ):=count.trans (add_le_add (le_refl _) paid)
    _=(deleteCap+1)*n/(R n:ℚ):=by ring


/-- The actual host maximum inherits the proved size of the sampler, minus the
single universal deletion allowance. -/
theorem eventual_host_bound {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∀{host : Finset GridPoint} (E : HostPopulation.Construction c n host)
      (_w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
      (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n),
      HostPopulation.PatternLaw E→20≤R n→
      10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ)→E.H^2600≤(n:ℚ)→
      ∀B : List GridPoint,B.Sublist (squarePoints n)→host=B.toFinset→
      (actualUnion E load degrees).average (fun S=>(S.card:ℚ))-(deleteCap+1)*n/(R n:ℚ)≤(hostMaximum B:ℚ) := by
  filter_upwards [eventual_deletion cp] with n deletion
  intro host E w load degrees law rank om room B sub same
  exact (sub_le_sub_left (deletion E w load degrees law rank om room) _).trans
    (actual_host_score E load degrees B sub same)

end
end NoFourCircle.HostDeletion
