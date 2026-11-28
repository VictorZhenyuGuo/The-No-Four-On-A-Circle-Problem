import NoFourOnACircleV3_3_HostReflectionCutoff
import NoFourOnACircleV3_3_HostReflectionIntegral

/-! # The complete second moment on every represented axis -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation RootTestGeometry MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000
set_option maxRecDepth 8192

theorem retained_axis_at {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 68+4*truncationOrder n≤R n) (i : Index (R n)) (z : ℤ) :
    let a:=commonAxis i z
    ((|physicalRetained E a-formalRetained E (direction (R n) i) a|:ℚ):ℝ)≤25*(realWidth c n)^(-21:ℝ):=by
  have gpos : 0<realWidth c n:=Real.exp_pos _
  apply retained_axis_from_pairs E i z _ (by positivity)
  intro e he f hf reg
  exact regular_pair_moment E law w load rank i z e f he hf reg

theorem axis_second_at {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 68+4*truncationOrder n≤R n)
    (omissions : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ))
    (i : Index (R n)) (z : ℤ) :
    let a:=commonAxis i z
    |(axisMoment E a:ℝ)-(formalMoment E (direction (R n) i) a:ℝ)|≤(realWidth c n)^(-20:ℝ):=by
  intro a
  let b:=direction (R n) i
  have hh : (100:ℚ)≤E.H:=by exact_mod_cast w.width
  have p:=(retained_loss E a).trans (host_omitted_mass E w.first w.second load a hh)
  have h:=formal_exception_loss E load w.first w.second w.trial hh b a
  have h₁ : (1:ℚ)≤E.H:=by linarith only [hh]
  have q:=h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide : 1590≤2600)) (by norm_num : (0:ℚ)≤5)) (Nat.cast_nonneg n))
  have left:= (Rat.cast_le (K:=ℝ)).mpr p
  have right:= (Rat.cast_le (K:=ℝ)).mpr q
  have between:=retained_axis_at E law w load rank i z
  dsimp only at between
  change ((|physicalRetained E a-formalRetained E b a|:ℚ):ℝ)≤_ at between
  push_cast at left right between
  have tri:=abs_sub_le (axisMoment E a:ℝ) (physicalRetained E a:ℝ) (formalMoment E b a:ℝ)
  have two:=abs_sub_le (physicalRetained E a:ℝ) (formalRetained E b a:ℝ) (formalMoment E b a:ℝ)
  rw [abs_sub_comm (formalMoment E b a:ℝ)] at right
  have G100:=w.width.trans E.bandwidth.2
  apply le_trans _ (spend_reserve (G:=realWidth c n) (C:=26) (by linarith only [G100]) (by linarith only [G100]))
  change |(axisMoment E a:ℝ)-(formalMoment E b a:ℝ)|≤_
  have om : 5*(E.H:ℝ)^2600/(n:ℝ)+5*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ):=by
    calc
      _=10*(E.H:ℝ)^2600/(n:ℝ):=by ring
      _≤_:=omissions
  linarith only [tri,two,left,right,between,om]

/-- If no heavy chord realizes the axis, its two second moments vanish
for every reference direction in the inventory. -/
theorem empty_axis_second {c n host} (E : HostPopulation.Construction c n host) (a : Axis) (b : Direction)
    (hb : b∈(HostTransfer.modelData E).model.dirs) (empty : reflectedSupport E a=∅) :
    axisMoment E a=0 ∧ formalMoment E b a=0:=by
  have none : reflectedPairs (HostTransfer.modelData E).sites.toFinset (aligned b) a=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨p,q,neq,aligned,axis⟩:=(mem_pairs ..).mp he
    have on : e∈reflectedSupport E a:=(mem_pairs ..).mpr ⟨p,q,neq,List.any_eq_true.mpr ⟨b,hb,aligned⟩,axis⟩
    simp only [empty,Finset.notMem_empty] at on
  constructor
  · rw [full_pair_sum];simp only [empty,Finset.sum_empty,zero_div]
  · unfold formalMoment
    rw [HostPairLoss.reference_second (HostTransfer.modelData E).model b a (HostThird.sites_nodup (HostTransfer.modelData E))]
    change (∑e∈reflectedPairs (HostTransfer.modelData E).sites.toFinset (aligned b) a,∑f∈reflectedPairs (HostTransfer.modelData E).sites.toFinset (aligned b) a,(1-(HostTransfer.modelData E).model.occupancy a)*referenceWeight (HostTransfer.modelData E).model b e*referenceWeight (HostTransfer.modelData E).model b f)/(n:ℚ)^4=0
    simp only [none,Finset.sum_empty,zero_div]


end
end NoFourCircle.ThirdLayer.HostMergedRootLines
