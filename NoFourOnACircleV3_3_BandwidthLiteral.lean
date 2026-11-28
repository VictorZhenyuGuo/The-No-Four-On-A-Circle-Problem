import NoFourOnACircleV3_3_PrescribedBandwidthParameters

namespace NoFourCircle.PrescribedBandwidth
open PaperScale BandwidthImplementation
noncomputable section

/-- The Appendix B rational bandwidth claim for every H>=R, including H>n.
This existence statement does not impose the sampler's subpolynomial window. -/
theorem literal_rational_execution (n : ℕ) (H : ℝ) (large : 3≤R n) (lower : (R n:ℝ)≤H) :
    ∃q : ℚ,2<q ∧ (R n:ℝ)≤q ∧ (q:ℝ)≤H ∧ H/2≤q ∧
      ∀N≤n,CyclicProjection.halfBand N q=⌊(N:ℝ)/H⌋₊ := by
  have r3 : (3:ℝ)≤R n := by exact_mod_cast large
  rcases eq_or_lt_of_le lower with eq|lt
  · obtain ⟨q,qp,ql,qu,floors⟩ := rational_above_rank n H large lower
    exact ⟨q,qp,ql,qu,by linarith only [eq,r3,ql],floors⟩
  · have hp : 2<H := by linarith only [r3,lower]
    have positive : 0<min (H/2) (H-(R n:ℝ)) := lt_min (by linarith only [hp]) (sub_pos.mpr lt)
    obtain ⟨q,qp,qu,near,floors⟩ := rational_bandwidth n hp positive
    refine ⟨q,qp,?_,qu,?_,floors⟩
    · have bound := min_le_right (H/2) (H-(R n:ℝ))
      linarith only [near,bound]
    · have bound := min_le_left (H/2) (H-(R n:ℝ))
      linarith only [near,bound]

/-- The reciprocal error follows from the one floor equality, for arbitrary
positive n,H,q; it is not conditional on construction of a random sampler. -/
theorem literal_floor_reciprocal {n : ℕ} {H : ℝ} {q : ℚ}
    (np : 0<n) (hp : 0<H) (_qp : 0<q)
    (floor : CyclicProjection.halfBand n q=⌊(n:ℝ)/H⌋₊) :
    1/(q:ℝ)≤1/H+1/(n:ℝ) := by
  let j := ⌊(n:ℝ)/H⌋₊
  have nn : (0:ℝ)<n := by exact_mod_cast np
  change ((n:ℚ)/q).floor.toNat=j at floor
  have step : ((n:ℚ)/q).floor<(j:ℤ)+1 := by omega
  have bound := Rat.floor_lt_iff.mp step
  have br : (n:ℝ)/q<(j:ℝ)+1 := by exact_mod_cast bound
  have jl : (j:ℝ)≤(n:ℝ)/H := Nat.floor_le (div_nonneg nn.le hp.le)
  apply (le_of_mul_le_mul_right (a:=(n:ℝ)) ?_ nn)
  calc
    _ = (n:ℝ)/q := by ring
    _ ≤ (n:ℝ)/H+1 := by linarith only [br,jl]
    _ = _ := by field_simp

end
end NoFourCircle.PrescribedBandwidth
