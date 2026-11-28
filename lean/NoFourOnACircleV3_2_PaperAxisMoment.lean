import NoFourOnACircleV3_2_AxisMoment
import NoFourOnACircleV3_2_PaperPatternLaw

namespace NoFourCircle.MomentVacancy
open FirstLineGraph FirstSource FirstDirections SecondGraph SecondGeometry TwoColourPopulation
open PaperPattern AxisAssignments RootTestVariance RootTestGeometry RowConditional SourceMatching PaperScale
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The axis-vacancy conclusion of Section 5 for every actual heavy
bisector.  Only the first matching law is supplied as an argument;
the uniform two-colour input is obtained from Section 3. -/
theorem paper_axis_moment : ∀ᶠ n : ℕ in Filter.atTop, ∀(w : Window n) (hn : 1≤n) (L : Law) (μ H σ : ℚ)
    (hp : 2<H) (_ml : 0<μ) (_nm : (n:ℚ)*μ≤1) (_s1 : σ≤1) (_rH : (R n:ℝ)≤(H:ℝ))
    (_sl : (n:ℝ)^(-(1/20):ℝ)≤(σ:ℝ)) (dl : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (du : (D₂ n H σ:ℝ)≤2*n),
    SourceLaw L (gridOK n (dirs (R n))) μ (εn n) ((B n)^10001) →
    (∀o∈L.outcomes,gridOK n (dirs (R n)) o=true) →
    ∀(i : Dir (R n)) (c : ℤ),
    let α:=(n:ℚ)*μ
    let β:=(n:ℚ)*secondScale n H σ/W H
    let d:=point (direction (R n) i)
    |((joint w hn L H σ hp dl du).average (vacancy (R n) d c):ℝ) -
      (1-(α:ℝ)*(β:ℝ)*(density n H d c:ℝ))| ≤
       (n:ℝ)^(-(2/5):ℝ)*Real.exp (198*Real.log (((H:ℝ)+2)*4)) := by
  have logn:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [paper_pattern,logn.eventually_ge_atTop 200000] with n law big
  have two : 2≤R n := Nat.le_floor (by norm_num only [Nat.cast_ofNat];change 200000≤Real.log (n:ℝ) at big;linarith)
  intro w hn L μ H σ hp ml nm s1 rH sl dl du src support i c
  apply axis_indicator w hn L H σ hp dl du support _ _ _ (by positivity) i c
  rintro ⟨u,p⟩ pair
  have inf:=ReflectionCount.pair_mem pair
  obtain ⟨x,rfl⟩:=(board_label n _).mp inf.2.1
  have legal:=singletons_compatible (r:=R n) u (label x) inf.1 inf.2.1 inf.2.2.1.symm
  have okI : gridOK n (dirs (R n)) [u]=true:=(as_ok ..).mp (by simpa using legal.2.1)
  have okQ : gridOK n (dirs (R n)) ([x].map label)=true:=(as_ok ..).mp (by simpa using legal.2.2.1)
  have s:=law w hn L μ H σ hp ml nm s1 rH sl dl du src support [u] [x]
    (by simp) (by simp) (by simp) okI okQ (by simpa using inf.2.2.1) (by simpa using two)
    (by simpa using legal.2.2.2)
  dsimp only at s ⊢
  push_cast at s
  norm_num [present,List.length_cons,List.length_nil,List.map_cons,List.map_nil] at s ⊢
  exact s

end
end NoFourCircle.MomentVacancy
