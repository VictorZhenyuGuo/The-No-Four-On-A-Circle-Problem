import NoFourOnACircleV3_2_FinitePattern
import NoFourOnACircleV3_2_PaperBandwidthWindow
import NoFourOnACircleV3_2_JointSupport

/-! # The two-layer pattern theorem at the manuscript's selected bandwidth -/
namespace NoFourCircle.TwoColourPopulation
open FirstLineGraph FirstDirections FirstSource SecondGraph SecondGeometry
open PaperScale RootTestVariance RootTestGeometry RowConditional JointPattern.Grid PaperPattern
open BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

/-- The construction uses one old law and one physical second-stage sampling
scheme, independently of the pair of queried site sets. -/
structure Construction (c : ℝ) (n : ℕ) where
  window : Window n
  positive : 1≤n
  prior : Law
  μ : ℚ
  H : ℚ
  σ : ℚ
  width : 2<H
  bandwidth : (R n:ℝ)≤(H:ℝ) ∧ (H:ℝ)≤realWidth c n
  floors : ∀k≤n,CyclicProjection.halfBand k H=⌊(k:ℝ)/realWidth c n⌋₊
  slack : (n:ℝ)^(-(1/20):ℝ)≤(σ:ℝ) ∧ (σ:ℝ)≤2*(n:ℝ)^(-(1/20):ℝ) ∧ σ≤1
  minDegree : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)
  maxDegree : (D₂ n H σ:ℝ)≤2*n
  firstLaw : SourceLaw prior (gridOK n (dirs (R n))) μ (εn n) ((B n)^10001)
  support : ∀o∈prior.outcomes,gridOK n (dirs (R n)) o=true

def Construction.population {c n} (E : Construction c n) :=
  joint E.window E.positive E.prior E.H E.σ E.width E.minDegree E.maxDegree

def Construction.prob {c n} (E : Construction c n) (I Q : List GridPoint) :=
  E.population.average (fun o=>occurs I o.1*occurs Q o.2)

def Construction.α {c n} (E : Construction c n) := (n:ℚ)*E.μ
def Construction.β {c n} (E : Construction c n) := (n:ℚ)*secondScale n E.H E.σ/W E.H

def PatternLaw {c n} (E : Construction c n) :=
  ∀(I Q : List GridPoint),I.Nodup → Q.Nodup → I.length+Q.length≤R n →
    if PaperCompatible n (R n) I.toFinset Q.toFinset then
      ((|(n:ℚ)^(I.length+Q.length)*E.prob I Q-E.α^I.length*E.β^Q.length*kernels n E.H I Q|:ℚ):ℝ)
        ≤ (n:ℝ)^(-(2/5):ℝ)*Real.exp (66*(((I.length+Q.length:ℕ):ℝ)+1)*
          Real.log (((E.H:ℝ)+2)*(((I.length+Q.length:ℕ):ℝ)+2))) else E.prob I Q=0

end
end NoFourCircle.TwoColourPopulation
