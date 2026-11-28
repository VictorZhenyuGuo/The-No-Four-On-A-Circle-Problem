import NoFourOnACircleV3_3_HostSharpThirdSpread
import NoFourOnACircleV3_3_HostUnionGeometry

namespace NoFourCircle.ThirdLayer.HostThirdSpread
noncomputable section
def coarseQuartetCap : ℚ:=8*(2*rootCap)^4
end
end NoFourCircle.ThirdLayer.HostThirdSpread

namespace NoFourCircle.HostDeletion
open ThirdLayer.TwoAxisRoots ThirdLayer ThirdLayer.HostThirdSpread ThirdLayer.HostMergedRootLines ThirdLayer.PopulationTransfer
open ThirdGraph TwoColourPopulation PaperScale BandwidthImplementation JointPattern
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 2400
variable {c : ℝ} {n : ℕ} {host : Finset GridPoint} (E : HostPopulation.Construction c n host)
  (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
  (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n)

include w

theorem actual_ordinary_four (law : HostPopulation.PatternLaw E) (rank : 20≤R n)
    (loss : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ))
    (Z : Finset ThirdLayer.Site) (box : Z⊆grid n) (size : Z.card≤4) (safe : nonSpecial Z) :
    (actualUnion E load degrees).average (fun Y=>event Y Z)≤ordinaryCap/(n:ℚ)^Z.card:=
  ordinary_four E law w load rank loss _ (HostThird.actual_spread E load degrees) Z box size safe

theorem actual_coarse_four (Z : Finset ThirdLayer.Site) (box : Z⊆grid n) (size : Z.card≤4) :
    let K:=max (2*SecondGraph.W E.H) (weightBound E.H)
    (actualUnion E load degrees).average (fun Y=>event Y Z)≤8*(2*K/(n:ℚ))^Z.card:=
  coarse_four E w load _ (HostThird.actual_spread E load degrees) Z box size

theorem actual_coarse_quartet (Z : Finset ThirdLayer.Site) (box : Z⊆grid n) (size : Z.card=4) :
    (actualUnion E load degrees).average (fun Y=>event Y Z)≤HostThirdSpread.coarseQuartetCap*E.H^16/(n:ℚ)^4:=by
  have H : 1≤E.H:=by linarith only [E.width]
  have h0:=zero_le_one.trans H
  have pos : 0<(n:ℚ):=by exact_mod_cast E.positive
  have eq : weightBound E.H=rootCap*E.H^4:=by unfold weightBound rootCap;ring
  have b : 2*SecondGraph.W E.H≤weightBound E.H:=by
    have h : (1+E.H)^4≤(2*E.H)^4:=pow_le_pow_left₀ (by linarith only [H]) (by linarith only [H]) _
    have t:=mul_le_mul_of_nonneg_right (show (32:ℚ)≤rootCap by norm_num [rootCap]) (pow_nonneg h0 4)
    dsimp only [SecondGraph.W];rw [eq];nlinarith only [h,t]
  have law:=actual_coarse_four E w load degrees Z box size.le
  dsimp only at law
  rw [max_eq_right b,size,eq,div_pow] at law
  apply law.trans_eq;unfold HostThirdSpread.coarseQuartetCap;ring

end
end NoFourCircle.HostDeletion
