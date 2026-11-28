import NoFourOnACircleV3_3_LogarithmicSamplerWindow
import NoFourOnACircleV3_3_PrescribedDeletionNumerics
import NoFourOnACircleV3_3_HostThreeLayerTheorem
import NoFourOnACircleV3_3_PaperConstants

/-! Actual three-layer sampling and alteration at the prescribed H=log n. -/
namespace NoFourCircle.PrescribedBandwidth
open Filter Real PaperScale BandwidthImplementation FirstSource ThirdGraph TwoColourPopulation
open ThirdLayer.HostGenericTransfer ThirdLayer.HostMergedRootLines ThirdLayer.PopulationTransfer
noncomputable section
set_option maxHeartbeats 1000000

/-- A single actual host experiment with all moment orders and its actual third
matching. The size and deletion fields are proved by logarithmic_three_layer. -/
structure ThreeLayerSample (c : ℝ) (n : ℕ) (host : Finset GridPoint) where
  source : HostPopulation.Construction c n host
  window : MomentPaperWindow source
  load : HostThird.LoadWindow (HostTransfer.modelData source)
  degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound source.H) source.σ:ℝ) ∧
    (D₃ n (HostThird.weightBound source.H) source.σ:ℝ)≤2*n
  near : HostThird.NearUnit source
  law : HostPopulation.PatternLaw source
  positive_intensity : 0<source.μ
  comparison : HostThird.physicalComparison source
  moments : ∀k,PhysicalMoments source (momentError n (realWidth c n) k)
  spread : HostThird.ConditionalSpread source (HostThird.actualLast source load degrees)
  size : (let ρ:=(HostTransfer.modelData source).density;
    min (3*ρ) (1+3*ρ/2)*(n:ℚ)-30000*(n:ℚ)/source.H≤
      (HostDeletion.actualUnion source load degrees).average (fun Z=>(Z.card:ℚ)))
  deletion : Alteration.expectedObstructions (HostDeletion.actualExperiment source load degrees).trials≤
    (HostDeletion.deleteCap+1)*n/(R n:ℚ)

/-- This constructs the logarithmic branch all the way through the third
matching and the proved deletion budget; no moment or counting input is assumed. -/
theorem logarithmic_three_layer : ∀ᶠ n : ℕ in atTop,
    ∃c : ℝ,0<c ∧ realWidth c n=log (n:ℝ) ∧
      ∀host : Finset GridPoint,(∀p∈host,p∈squarePoints n) →
        0<(HostAxisMass.allowed n host).length → Nonempty (ThreeLayerSample c n host) := by
  let ad:=logarithmic_admissible
  filter_upwards [logarithmic_moment_transfer,logarithmic_paper_window,logarithmic_physical_comparison,
    third_degree_scales ad,power_room ad,seventh ad,omissions ad,zero_rate ad,
    actual_power ad 1 (1/100000) (by norm_num),
    asymmetric_budget ad ThirdLayer.HostThirdSpread.coarseQuartetCap HostDeletion.scalar_caps.2.1,
    HostThird.third_size,PaperConstants.rank_tendsto.eventually_ge_atTop 20]
    with n give makeWindow compare degrees room seventh omissionBound zeroBound width arithmetic third rank
  obtain ⟨c,cp,eq,src⟩:=give
  refine ⟨c,cp,eq,?_⟩
  intro host inside positive
  obtain ⟨E,near,law,mu,gw,load,_,_,_,mom⟩:=src host positive
  let mw:=makeWindow E eq gw
  let cmp:=compare E eq mom
  let ds:=degrees E eq
  have powroom:=room E eq
  have small:=omissionBound E eq gw.width
  obtain ⟨δ,non,env,_,err⟩:=zeroBound E eq gw.width
  have Ewidth : (E.H:ℝ)≤(n:ℝ)^(1/100000:ℝ) := by simpa only [pow_one] using width E eq
  have old:=old_mass_bound E law near mw inside (by omega) Ewidth δ non env err
  have lower:=third host E load ds cmp (by exact_mod_cast gw.width) powroom (seventh E eq)
  have size:=HostThird.union_size_from_old E load ds lower old
  have count:=HostDeletion.finite_deletion E mw load ds law rank small powroom
  have paid : (SquareDeletion.asymmetric n).card*
      (ThirdLayer.HostThirdSpread.coarseQuartetCap*E.H^16/(n:ℚ)^4)≤n/(R n:ℚ) := by
    convert arithmetic E eq using 1
    ring
  have deletion : Alteration.expectedObstructions (HostDeletion.actualExperiment E load ds).trials≤
      (HostDeletion.deleteCap+1)*n/(R n:ℚ) := by
    calc
      _≤HostDeletion.deleteCap*n/(R n:ℚ)+n/(R n:ℚ) := count.trans (add_le_add (le_refl _) paid)
      _=_ := by ring
  exact ⟨⟨E,mw,load,ds,near,law,mu,cmp,by simpa only [eq] using mom,
    HostThird.actual_spread E load ds,size,deletion⟩⟩

end
end NoFourCircle.PrescribedBandwidth
