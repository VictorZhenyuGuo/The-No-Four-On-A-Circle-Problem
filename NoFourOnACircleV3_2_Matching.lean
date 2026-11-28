import NoFourOnACircleV3_2_OriginalParameters
import NoFourOnACircleV3_2_ZeroRank

/-! # Section 2 of the manuscript

The joint estimate is proved for a single, explicitly constructed
probability law for each graph. All sufficiently-large thresholds are
uniform in the graph, its type data, the targets and their number. -/
namespace NoFourCircle.PaperMatching
open Filter NibbleSchedule PaperScale NibbleScale

/-- Lemma 2.1, including empty target lists and rank-zero hypergraphs.
No upper bound on the number of edges is needed in this finite model. -/
theorem matching_lemma :
    ∀ᶠ n : ℕ in atTop, ∀ (G : FiniteTypedHypergraph) (k : G.VertexType→ℕ) (d : ℝ)
      (θ : G.VertexType→ℝ), G.vertexCount≤n^3 → Data n G k d θ →
        ∃ law : G.MatchingLaw, PaperLaw n G k d θ law := by
  filter_upwards [eventually_window] with n w G k d θ hv data
  by_cases hr : 0<(canonicalSlots G k).length
  · exact positive_rank w data hv hr
  · have zr : (canonicalSlots G k).length=0 := by omega
    obtain ⟨law,uni⟩ := zero_uniform w data zr (scale (B n) (-51000))
      (zpow_nonneg (Nat.cast_nonneg _) _) ((B n)^10001)
    exact ⟨law,transfer w (intensity_original w data) uni⟩

end NoFourCircle.PaperMatching
