import NoFourOnACircleV3_3_HostGenericReflectionCutoff
import NoFourOnACircleV3_3_HostReflectionIntegral

/-! # The complete second moment on every represented axis -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines Filter FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation RootTestGeometry MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000
set_option maxRecDepth 8192

theorem retained_axis_at {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (k : ℕ) (w : Window E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 68+4*k≤R n) (i : Index (R n)) (z : ℤ) :
    let a:=commonAxis i z
    ((|physicalRetained E a-formalRetained E (direction (R n) i) a|:ℚ):ℝ)≤(24*sourceError n E.H k+20000*(E.H:ℝ)^(2000:ℝ)*256^k/(k.factorial:ℝ)):=by
  have spos : 0≤sourceError n E.H k:=by unfold sourceError;positivity
  have hpos : 0≤(E.H:ℝ):=by linarith only [w.width]
  apply retained_axis_from_pairs E i z _ (by positivity)
  intro e he f hf reg
  exact regular_pair_moment E law k w load rank i z e f he hf reg

theorem axis_second_at {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (k : ℕ) (w : Window E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 68+4*k≤R n)
    (i : Index (R n)) (z : ℤ) :
    let a:=commonAxis i z
    |(axisMoment E a:ℝ)-(formalMoment E (direction (R n) i) a:ℝ)|≤
      24*sourceError n E.H k+20000*(E.H:ℝ)^(2000:ℝ)*256^k/(k.factorial:ℝ)+10*(E.H:ℝ)^2600/(n:ℝ):=by
  intro a
  let b:=direction (R n) i
  have hh : (100:ℚ)≤E.H:=by exact_mod_cast w.width
  have p:=(retained_loss E a).trans (host_omitted_mass E w.first w.second load a hh)
  have h:=formal_exception_loss E load w.first w.second w.trial hh b a
  have h₁ : (1:ℚ)≤E.H:=by linarith only [hh]
  have q:=h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide : 1590≤2600)) (by norm_num : (0:ℚ)≤5)) (Nat.cast_nonneg n))
  have left:= (Rat.cast_le (K:=ℝ)).mpr p
  have right:= (Rat.cast_le (K:=ℝ)).mpr q
  have between:=retained_axis_at E law k w load rank i z
  dsimp only at between
  change ((|physicalRetained E a-formalRetained E b a|:ℚ):ℝ)≤_ at between
  push_cast at left right between
  have tri:=abs_sub_le (axisMoment E a:ℝ) (physicalRetained E a:ℝ) (formalMoment E b a:ℝ)
  have two:=abs_sub_le (physicalRetained E a:ℝ) (formalRetained E b a:ℝ) (formalMoment E b a:ℝ)
  rw [abs_sub_comm (formalMoment E b a:ℝ)] at right
  change |(axisMoment E a:ℝ)-(formalMoment E b a:ℝ)|≤_
  have bound:=tri.trans (add_le_add left (two.trans (add_le_add between right)))
  convert bound using 1
  ring

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
