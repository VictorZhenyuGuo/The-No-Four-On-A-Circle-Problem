import NoFourOnACircleV3_3_HostReflectionTails
import NoFourOnACircleV3_3_HostReflectionDomain

/-! # The complete second moment on every represented axis -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation RootTestGeometry MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000
set_option maxRecDepth 8192

theorem retained_axis_from_pairs {c n host} (E : HostPopulation.Construction c n host)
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
    change (∑t∈U,actualPair E a t.1 t.2)/(n:ℚ)^2-(∑t∈U,(1-(HostTransfer.modelData E).model.occupancy a)*referenceWeight (HostTransfer.modelData E).model b t.1*referenceWeight (HostTransfer.modelData E).model b t.2)/(n:ℚ)^4=_
    unfold f fullBase
    change (∑t∈U,actualPair E a t.1 t.2)/(n:ℚ)^2-(∑t∈U,(1-(HostTransfer.modelData E).occupancy a)*referenceWeight (HostTransfer.modelData E).model b t.1*referenceWeight (HostTransfer.modelData E).model b t.2)/(n:ℚ)^4=_
    rw [Finset.sum_sub_distrib,←Finset.sum_div]
    ring
  have inclusion : U⊆reflectedPairs (grid n) (HostTransfer.modelData E).model.heavy a×ˢreflectedPairs (grid n) (HostTransfer.modelData E).model.heavy a:=by
    intro t ht
    obtain ⟨he,hf⟩:=Finset.mem_product.mp (Finset.mem_filter.mp ht).1
    exact Finset.mem_product.mpr ⟨reflected_grid E a he,reflected_grid E a hf⟩ 
  have bound:=reflected_integral_error n E.positive (HostTransfer.modelData E).model.heavy a U inclusion f (fun _=>0)
    C C0 (by
      intro t ht
      obtain ⟨m,reg⟩:=Finset.mem_filter.mp ht
      obtain ⟨he,hf⟩:=Finset.mem_product.mp m
      simpa only [abs_zero,Rat.cast_zero,add_zero] using each t.1 he t.2 hf reg.2)
  rw [glue];simpa only [Finset.sum_const_zero,zero_div,abs_zero,Rat.cast_zero,add_zero] using bound

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
