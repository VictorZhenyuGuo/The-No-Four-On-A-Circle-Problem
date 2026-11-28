import NoFourOnACircleV3_3_HostThirdSize
import NoFourOnACircleV3_3_HostModelComparison

/-! # One actual host population with the full pre-deletion size estimate -/
namespace NoFourCircle.HostThird
open ThirdLayer.PopulationTransfer ThirdLayer.HostMergedRootLines RootTestGeometry RootTestVariance PaperScale ThirdGraph Filter BandwidthImplementation
noncomputable section

theorem union_size_rank {c n host} (E : HostPopulation.Construction c n host)
    (w : LoadWindow (HostTransfer.modelData E))
    (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n)
    (size : min (3*(HostTransfer.modelData E).density) (1+3*(HostTransfer.modelData E).density/2)*(n:ℚ)-30000*(n:ℚ)/E.H≤
      (unionLaw E (actualLast E w ds)).average (fun Z=>(Z.card:ℚ))) :
    (2+(HostTransfer.modelData E).prefactor)*(HostTransfer.modelData E).density*(n:ℚ)-30000*(n:ℚ)/(R n:ℚ)≤
      (unionLaw E (actualLast E w ds)).average (fun Z=>(Z.card:ℚ)) := by
  have rp : (0:ℚ)<R n:=by exact_mod_cast E.window.positiveR
  have rh : (R n:ℚ)≤E.H:=by exact_mod_cast E.bandwidth.1
  have loss:=div_le_div_of_nonneg_left (show (0:ℚ)≤30000*n by positivity) rp rh
  have eq:=(prefactor_and_mass (HostTransfer.modelData E) w.density (density_bounds _).2).2.2
  rw [eq]
  exact (sub_le_sub_left loss _).trans size

theorem paper_predeletion_size : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∀host : Finset GridPoint,(∀p∈host,p∈squarePoints n) → 0<(HostAxisMass.allowed n host).length →
    ∃(E : HostPopulation.Construction c n host) (_mw : MomentPaperWindow E)
      (w : LoadWindow (HostTransfer.modelData E))
      (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n),
      NearUnit E ∧ HostPopulation.PatternLaw E ∧ 0<E.μ ∧ 68+4*truncationOrder n≤R n ∧
      physicalComparison E ∧ ConditionalSpread E (actualLast E w ds) ∧
      (let ρ:=(HostTransfer.modelData E).density;
        min (3*ρ) (1+3*ρ/2)*(n:ℚ)-30000*(n:ℚ)/E.H≤
          (unionLaw E (actualLast E w ds)).average (fun Z=>(Z.card:ℚ))) := by
  obtain ⟨c,cp,all⟩:=paper_host_model_moments
  refine ⟨c,cp,?_⟩
  filter_upwards [all,degree_scales cp,paper_power_room cp,bandwidth_seventh cp,third_size]
    with n model degrees room seventh size
  intro host inside positive
  obtain ⟨E,near,mw,law,mu,rank,w,cmp,old⟩:=model host inside positive
  have ds:=degrees host E
  have wide : (100:ℚ)≤E.H:=by exact_mod_cast mw.width
  have third:=size host E w ds cmp wide (room host E) (seventh host E)
  exact ⟨E,mw,w,ds,near,law,mu,rank,cmp,actual_spread E w ds,union_size_from_old E w ds third old⟩


theorem paper_predeletion_rank : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∀host : Finset GridPoint,(∀p∈host,p∈squarePoints n) → 0<(HostAxisMass.allowed n host).length →
    ∃(E : HostPopulation.Construction c n host) (_mw : MomentPaperWindow E)
      (w : LoadWindow (HostTransfer.modelData E))
      (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n),
      NearUnit E ∧ HostPopulation.PatternLaw E ∧ 0<E.μ ∧ 68+4*truncationOrder n≤R n ∧
      physicalComparison E ∧ ConditionalSpread E (actualLast E w ds) ∧
      (2+(HostTransfer.modelData E).prefactor)*(HostTransfer.modelData E).density*(n:ℚ)-30000*(n:ℚ)/(R n:ℚ)≤
        (unionLaw E (actualLast E w ds)).average (fun Z=>(Z.card:ℚ)) := by
  obtain ⟨c,cp,all⟩:=paper_predeletion_size
  refine ⟨c,cp,?_⟩
  filter_upwards [all] with n data
  intro host inside pos
  obtain ⟨E,mw,w,ds,near,law,mu,rank,cmp,spread,size⟩:=data host inside pos
  exact ⟨E,mw,w,ds,near,law,mu,rank,cmp,spread,union_size_rank E w ds size⟩

end
end NoFourCircle.HostThird
