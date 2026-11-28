import NoFourOnACircleV3_3_HostPaperWindow

/-! # Order-independent hypotheses for the physical moment transfer -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open PaperScale TwoColourPopulation
noncomputable section

/-- Only elementary intensity, occupancy and bandwidth restrictions. In
particular this window assumes no estimate for a truncation error. -/
structure Window {c n host} (E : HostPopulation.Construction c n host) : Prop where
  first : 0≤E.α ∧ E.α≤1
  second : 0≤E.β ∧ E.β≤1
  trial : ∀a,0≤(HostTransfer.modelData E).occupancy a ∧ (HostTransfer.modelData E).occupancy a≤1
  width : (100:ℝ)≤E.H
  small : 2*SecondGraph.W E.H≤n

def Window.ofPaper {c n host} {E : HostPopulation.Construction c n host}
    (w : HostMergedRootLines.MomentPaperWindow E) : Window E :=
  ⟨w.first,w.second,w.trial,w.width,w.small⟩

def sourceError (n : ℕ) (H : ℝ) (k : ℕ) :=
  (n:ℝ)^(-(2/5):ℝ)*Real.exp (20000*((k:ℝ)+1)*Real.log ((H+2)*((k:ℝ)+2)))

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
