import NoFourOnACircleV3_2_Uniform
import NoFourOnACircleV3_2_PaperScale

namespace NoFourCircle.PaperMatching
open PaperScale NibbleSchedule NibbleScale

/-- Each inequality is uniform in the target family for a single law.
The intensity is defined before the graph or the family is sampled. -/
def PaperLaw (n : ℕ) (G : FiniteTypedHypergraph) (k : G.VertexType→ℕ) (d : ℝ)
    (u : G.VertexType→ℝ) (law : G.MatchingLaw) : Prop :=
  let S := paperIntensity n (canonicalSlots G k) u d
  (1-12*(n:ℝ)^(-(1/100000):ℝ) ≤ d*(S:ℝ) ∧ d*(S:ℝ) ≤ 1-2*(n:ℝ)^(-(1/100000):ℝ)) ∧
  ∀ es : List G.Edge, G.IsMatching es → (es.length : ℝ)≤(n:ℝ)^(1/10:ℝ) →
    (1-(n:ℝ)^(-(1/2):ℝ))*(S:ℝ)^es.length ≤ (G.inclusionProbability law es : ℝ) ∧
    (G.inclusionProbability law es : ℝ) ≤ (1+(n:ℝ)^(-(1/2):ℝ))*(S:ℝ)^es.length

theorem transfer {n : ℕ} {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {d : ℝ}
    {u : G.VertexType→ℝ} {law : G.MatchingLaw} (w : Window n)
    (intensity : let S := (paperIntensity n (canonicalSlots G k) u d : ℝ)
                 1-12*(n:ℝ)^(-(1/100000):ℝ) ≤ d*S ∧ d*S ≤ 1-2*(n:ℝ)^(-(1/100000):ℝ))
    (uni : G.UniformMatchingLaw law (paperIntensity n (canonicalSlots G k) u d)
      (scale (B n) (-51000)) ((B n)^10001)) : PaperLaw n G k d u law := by
  refine ⟨intensity,?_⟩
  intro es hm size
  let S := paperIntensity n (canonicalSlots G k) u d
  have S0 : (0:ℝ)≤(S:ℝ) := by exact_mod_cast uni.1
  obtain ⟨lo,hi⟩ := uni.2.2 es hm (w.target_bound size)
  have L := (Rat.cast_le (K := ℝ)).mpr lo
  have U := (Rat.cast_le (K := ℝ)).mpr hi
  push_cast at L U
  have err := w.relative_error
  have sp := pow_nonneg S0 es.length
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left err 1) sp).trans L,
         U.trans (mul_le_mul_of_nonneg_right (add_le_add_right err 1) sp)⟩

theorem positive_rank {n : ℕ} (w : Window n) {G : FiniteTypedHypergraph}
    {k : G.VertexType→ℕ} {d : ℝ} {u : G.VertexType→ℝ} (data : Data n G k d u)
    (nv : G.vertexCount≤n^3) (positive : 0<(canonicalSlots G k).length) :
    ∃ law : G.MatchingLaw, PaperLaw n G k d u law := by
  obtain ⟨inp,cap⟩ := paper_input w data positive
  exact ⟨_,transfer w (intensity_original w data)
    (UniformNibble.dyadic_uniform inp (w.vertex_bound nv) cap)⟩

end NoFourCircle.PaperMatching
