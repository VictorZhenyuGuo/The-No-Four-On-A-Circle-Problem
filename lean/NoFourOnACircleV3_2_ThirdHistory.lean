import NoFourOnACircleV3_2_ThirdParameters
import NoFourOnACircleV3_2_ThirdClip

namespace NoFourCircle.ThirdGraph
open FirstLineGraph FirstDirections SecondGraph FiniteTypedHypergraph NibbleProcess NibbleSchedule PaperScale
open SecondMatching TwoColourPopulation RootTestVariance
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 650000

/-- One frozen physical history before clipping. The list can omit all old and zero-weight sites. -/
structure History (n : ℕ) where
  old : Bool→Finset (Site n)
  raw : Site n→ℚ
  base : List (Site n)
  nd : base.Nodup
  W : ℚ
  σ : ℚ
  wp : 0<W
  slack : 0≤σ ∧ σ≤1
  bound : ∀p,0≤raw p ∧ raw p≤W
  lower : (n:ℝ)^(98/100:ℝ)≤(D₃ n W σ:ℝ)
  upper : (D₃ n W σ:ℝ)≤2*n

namespace History
variable {n : ℕ} (h : History n)
abbrev G := G₃ n h.old
abbrev D := D₃ n h.W h.σ
def cap (v : h.G.Vertex) := coeff (R n) (h.G.vertexType v)*n
def newWeight := ThirdClipping.clipped h.G h.base h.raw h.cap
def coin := ThirdClipping.coin h.G h.base h.raw h.cap h.W

theorem posCap (v : h.G.Vertex) : 0≤h.cap v := by
  apply mul_nonneg _ (Nat.cast_nonneg _)
  dsimp only [coeff];split <;> positivity

theorem valid (p) : 0≤h.coin p ∧ h.coin p≤1:=ThirdClipping.coin_valid _ _ _ _ _ h.wp h.bound h.posCap p

def tree := randomSubset h.base h.coin h.valid
abbrev passes := degreePass h.G (coeff (R n)) h.D

def failure := h.tree.expect (fun ys=>indicator (!(h.passes ys)))

def layer (w : Window n) (hn : 1≤n) : Population (List (Site n)) :=
  if co : h.G.CodegreeCap (codeLimit n) then
    bind (sampled h.tree) (fun ys=>branch h.G ys h.passes (kernel w hn h.old h.D co h.lower h.upper))
  else single []

end History
end
end NoFourCircle.ThirdGraph
