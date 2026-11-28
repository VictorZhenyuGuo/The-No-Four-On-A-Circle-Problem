import NoFourOnACircleV3_2_ThirdSizeTheorem
import NoFourOnACircleV3_2_PhysicalLoadCaps
/-! # The complete three-layer population, at the original growing parameters -/
namespace NoFourCircle.ThirdGraph
open FirstDirections FirstSource RootTestGeometry FirstLineGraph
open TwoColourPopulation PaperScale ThirdLayer.ThirdSpread ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open ThirdLayer.TwoAxisRoots ThirdLayer.FixedOrder ThirdLayer.MergedRootLines Filter BandwidthImplementation
noncomputable section

theorem three_layer_theorem : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,∃(E : Construction c n) (w : MomentPaperWindow E)
    (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n),
    NearUnit E ∧ PatternLaw E ∧ physicalComparison E ∧ LoadCaps E (2/n) ∧
    ConditionalSpread E (actualLast E w ds) ∧
    (n:ℚ)*(5/2-12800/(R n:ℚ))≤(unionLaw E (actualLast E w ds)).average (fun Z=>(Z.card:ℚ)) := by
  obtain ⟨c,cp,all⟩:=paper_model_moments
  refine ⟨c,cp,?_⟩
  filter_upwards [all,degree_scales cp,paper_power_room cp,square_size] with n data scale room bound
  obtain ⟨E,near,law,w,_,cmp,old⟩:=data
  have ds:=scale E;have caps:=square_load_caps E w
  exact ⟨E,w,ds,near,law,cmp,caps,actual_spread E w ds,bound E w ds cmp caps (room E w.width) old⟩

end
end NoFourCircle.ThirdGraph
