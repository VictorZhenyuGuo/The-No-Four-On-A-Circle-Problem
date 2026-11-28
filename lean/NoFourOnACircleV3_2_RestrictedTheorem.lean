import NoFourOnACircleV3_2_RestrictedGeometry
import NoFourOnACircleV3_2_ThreeLayerTheorem

/-! # Unconditional asymptotic for collinear four-sets and isosceles trapezoids -/
namespace NoFourCircle.SquareDeletion
open ThirdLayer ThirdLayer.ThirdSpread ThirdLayer.SquareReference ThirdLayer.MergedRootLines
open ThirdGraph PaperScale TwoColourPopulation Filter BandwidthImplementation
noncomputable section
open scoped Topology

theorem restricted_rate : ∀ᶠ n : ℕ in atTop,
    5*(n:ℝ)/2-(200000*(restrictedCap:ℝ))*n/Real.log n≤FRestricted n ∧
      2*FRestricted n+3≤5*n:=by
  obtain ⟨c,cp,data⟩:=three_layer_theorem
  have raw : ∀ᶠ n : ℕ in atTop, 5*(n:ℝ)/2-(restrictedCap:ℝ)*n/(R n:ℝ)≤FRestricted n:=by
    filter_upwards [data,rank_twenty,eventual_omissions cp,paper_power_room cp] with n datum rank om room
    obtain ⟨E,w,ds,_,law,_,_,_,size⟩:=datum
    have out:=restricted_lower_at E w ds law rank (om E w.width) (room E w.width) size
    convert (Rat.cast_le (K:=ℝ)).mpr out using 1; push_cast; rfl
  have b : 0≤restrictedCap:=by unfold restrictedCap;linarith only [scalar_caps.2.2]
  filter_upwards [natural_rate b raw,eventually_ge_atTop 2] with n lo hn
  exact ⟨lo,restricted_optimal_upper hn⟩

theorem restricted_limit : Tendsto (fun n : ℕ=>(FRestricted n:ℝ)/n) atTop (𝓝 (5/2:ℝ)):=by
  apply limit_from_rate
  filter_upwards [restricted_rate] with n b
  refine ⟨b.1,(le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr ?_⟩
  have u : 2*(FRestricted n:ℝ)+3≤5*n:=by exact_mod_cast b.2
  linarith only [u]

end
end NoFourCircle.SquareDeletion
