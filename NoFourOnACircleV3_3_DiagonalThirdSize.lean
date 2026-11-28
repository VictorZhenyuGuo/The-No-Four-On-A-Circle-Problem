import NoFourOnACircleV3_3_DiagonalActualMean

namespace NoFourCircle.DiagonalOverview
open scoped BigOperators
open Filter Real TwoColourPopulation ThirdLayer.PopulationTransfer FirstSource
open ThirdLayer.HostGenericTransfer RootTestGeometry RootTestVariance JointPattern.Grid
open FirstDirections PaperScale ThirdLayer.SquareReference ThirdLayer.ThirdSpread ThirdGraph
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

/-- Expected number of the actual third matching's points, averaged over the
same old source. The supported matching has no repeated point. -/
def thirdMean {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n) : ℚ :=
  ∑j∈(asExperiment E).atoms,E.population.mass j*
    ((ThirdGraph.physical E w degrees j).layer E.window E.positive).average (fun ys=>(ys.length:ℚ))

def hostThirdMean {c n} (E : HostPopulation.Construction c n (squareHost n))
    (w : HostThird.LoadWindow (HostTransfer.modelData E))
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n) : ℚ :=
  ∑j∈HostTransfer.atoms E,E.population.mass j*
    ((HostThird.physical E w degrees j).layer E.window E.positive).average (fun ys=>(ys.length:ℚ))

theorem mean_card_cap {α : Type} (P : Population (Finset α)) (n : ℕ)
    (cap : ∀o,2*(P.outcome o).card≤5*n) : P.average (fun Z=>(Z.card:ℚ))≤(5/2:ℚ)*n := by
  have each o : ((P.outcome o).card:ℚ)≤(5/2:ℚ)*n:=by
    have h : (2:ℚ)*(P.outcome o).card≤5*n:=by exact_mod_cast cap o
    linarith only [h]
  apply (Finset.sum_le_sum (fun o (_ : o∈Finset.univ)=>mul_le_mul_of_nonneg_left (each o) (P.nonneg o))).trans_eq
  rw [←Finset.sum_mul,P.total,one_mul]

theorem square_third_resource {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n) :
    oldSize E+thirdMean E w degrees≤(5/2:ℚ)*n := by
  rw [show oldSize E+thirdMean E w degrees=(actualUnion E w degrees).average (fun Z=>(Z.card:ℚ)) from
    (ThirdGraph.actual_union_size E w degrees).symm]
  apply mean_card_cap
  intro o
  have h:=ActualDeletion.actual_union_cap E w degrees o
  omega

theorem host_third_resource {c n} (E : HostPopulation.Construction c n (squareHost n))
    (w : HostThird.LoadWindow (HostTransfer.modelData E))
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n) :
    hostOldSize E+hostThirdMean E w degrees≤(5/2:ℚ)*n := by
  rw [show hostOldSize E+hostThirdMean E w degrees=(HostDeletion.actualUnion E w degrees).average (fun Z=>(Z.card:ℚ)) from
    (HostThird.actual_union_size E w degrees).symm]
  apply mean_card_cap
  intro o
  have h:=HostDeletion.actual_union_cap E w degrees o
  omega

theorem square_third_asymptotic {H : ℕ→ℝ} (allowed : PrescribedBandwidth.Admissible H) :
    ∀ᶠ n : ℕ in atTop,∀c (E : Construction c n) (w : MomentPaperWindow E)
      (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n),
      PatternLaw E→NearUnit E→(E.H:ℝ)≤H n→
        (thirdMean E w degrees:ℝ)≤(1/2+oldLoss n)*(n:ℝ) := by
  filter_upwards [square_old_size_asymptotic allowed] with n old
  intro c E w degrees law near wide
  have res : (oldSize E:ℝ)+(thirdMean E w degrees:ℝ)≤(5/2:ℝ)*n:=by
    have h:=(Rat.cast_le (K:=ℝ)).mpr (square_third_resource E w degrees)
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using h
  have low:=old c E law near wide
  nlinarith only [res,low]

theorem host_third_asymptotic {H : ℕ→ℝ} (allowed : PrescribedBandwidth.Admissible H) :
    ∀ᶠ n : ℕ in atTop,∀c (E : HostPopulation.Construction c n (squareHost n))
      (w : HostThird.LoadWindow (HostTransfer.modelData E))
      (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n),
      HostPopulation.PatternLaw E→HostThird.NearUnit E→(E.H:ℝ)≤H n→
        (hostThirdMean E w degrees:ℝ)≤(1/2+oldLoss n)*(n:ℝ) := by
  filter_upwards [host_old_size_asymptotic allowed] with n old
  intro c E w degrees law near wide
  have res : (hostOldSize E:ℝ)+(hostThirdMean E w degrees:ℝ)≤(5/2:ℝ)*n:=by
    have h:=(Rat.cast_le (K:=ℝ)).mpr (host_third_resource E w degrees)
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using h
  have low:=old c E law near wide
  nlinarith only [res,low]

/-- All three overview assertions on a single actual logarithmic experiment. -/
theorem logarithmic_full_overview (ε : ℝ) (ep : 0<ε) : ∀ᶠ n : ℕ in atTop,
    ∃c : ℝ,0<c ∧ BandwidthImplementation.realWidth c n=log (n:ℝ) ∧
      ∃M : PrescribedBandwidth.ThreeLayerSample c n (squareHost n),
        |(hostExpectedOld M.source:ℝ)/n-2/3|≤ε ∧
        (hostActualExpectedLabels M.source M.load M.degrees:ℝ)/(n:ℝ)≤5/3+ε ∧
        (hostThirdMean M.source M.load M.degrees:ℝ)/(n:ℝ)≤1/2+ε := by
  filter_upwards [logarithmic_diagonal_overview ε ep,
    host_third_asymptotic PrescribedBandwidth.logarithmic_admissible,
    old_loss_tends.eventually_le_const ep] with n src third small
  obtain ⟨c,cp,width,M,chords,labels⟩:=src
  refine ⟨c,cp,width,M,chords,labels,?_⟩
  have wide : (M.source.H:ℝ)≤log (n:ℝ):=width ▸ M.source.bandwidth.2
  have bound:=third c M.source M.load M.degrees M.law M.near wide
  have np : (0:ℝ)<n:=by exact_mod_cast (show 0<n from M.source.positive)
  exact (div_le_iff₀ np).mpr (bound.trans (mul_le_mul_of_nonneg_right (by linarith only [small]) np.le))

end
end NoFourCircle.DiagonalOverview
