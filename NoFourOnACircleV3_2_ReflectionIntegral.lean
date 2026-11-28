import NoFourOnACircleV3_2_ReflectionTails
import NoFourOnACircleV3_2_ReflectionDomain

/-! # The complete second moment on every represented axis -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open Filter FirstDirections FirstSource TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation RootTestGeometry MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000
set_option maxRecDepth 8192

theorem retained_axis_from_pairs {c n} (E : Construction c n)
    (i : Index (R n)) (z : ℤ) (C : ℝ) (C0 : 0≤C)
    (each : ∀e∈reflectedSupport E (commonAxis i z),∀f∈reflectedSupport E (commonAxis i z),
      ¬Exceptional (angleSet n) e f →
      ((|actualPair E (commonAxis i z) e f-fullBase E (direction (R n) i) (commonAxis i z) e f|:ℚ):ℝ)≤C/(n:ℝ)^2) :
    let a:=commonAxis i z
    ((|physicalRetained E a-formalRetained E (direction (R n) i) a|:ℚ):ℝ)≤C:=by
  intro a
  let A:=reflectedSupport E a
  let U:=regularDomain (angleSet n) A
  let b:=direction (R n) i
  let f (t : Chord×Chord):=actualPair E a t.1 t.2-fullBase E b a t.1 t.2
  have glue : physicalRetained E a-formalRetained E b a=(∑t∈U,f t)/(n:ℚ)^2:=by
    unfold physicalRetained formalRetained
    dsimp only
    rw [←reflection_support E i z,retained_domain,retained_domain]
    change (∑t∈U,actualPair E a t.1 t.2)/(n:ℚ)^2-(∑t∈U,(1-(model E).occupancy a)*referenceWeight (model E) b t.1*referenceWeight (model E) b t.2)/(n:ℚ)^4=_
    unfold f fullBase
    rw [Finset.sum_sub_distrib,←Finset.sum_div]
    ring
  have inclusion : U⊆A×ˢA:=Finset.filter_subset .. 
  have bound:=reflected_integral_error n E.positive (model E).heavy a U inclusion f (fun _=>0)
    C C0 (by
      intro t ht
      obtain ⟨m,reg⟩:=Finset.mem_filter.mp ht
      obtain ⟨he,hf⟩:=Finset.mem_product.mp m
      simpa only [abs_zero,Rat.cast_zero,add_zero] using each t.1 he t.2 hf reg.2)
  rw [glue];simpa only [Finset.sum_const_zero,zero_div,abs_zero,Rat.cast_zero,add_zero] using bound

end
end NoFourCircle.ThirdLayer.MergedRootLines
