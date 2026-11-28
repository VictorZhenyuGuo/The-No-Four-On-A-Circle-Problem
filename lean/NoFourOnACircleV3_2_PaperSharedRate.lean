import NoFourOnACircleV3_2_FourSiteRate
import NoFourOnACircleV3_2_PaperPatternLaw

/-! # The two-root, two-first-partner shared-vacancy rate at the paper's parameters -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open PaperScale SecondGraph SecondGeometry FirstDirections FirstLineGraph FirstSource RootTestGeometry RowConditional
open RootTestVariance TwoColourPopulation JointPattern.Grid TwoAxisRoots AxisVacancy Filter
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def layerAlpha (n : ℕ) (μ : ℚ) := (n:ℚ)*μ
def layerBeta {n : ℕ} (E : Experiment n) := (n:ℚ)*secondScale n E.height E.threshold/W E.height

set_option exponentiation.threshold 12000 in
/-- The one-column source estimate and the four-site submoment are both
derived from the original process. No pattern-comparison or moment
assumption is needed for this particular two-root contribution. -/
theorem paper_two_partner_vacancy : ∀ᶠ n : ℕ in atTop,
    ∀(E : Experiment n) (μ : ℚ),0<μ →(n:ℚ)*μ≤1 → E.threshold≤1 →
      (R n:ℝ)≤(E.height:ℝ) →(n:ℝ)^(-(1/20):ℝ)≤(E.threshold:ℝ) →
      SourceLaw E.prior (gridOK n (dirs (R n))) μ (εn n) ((B n)^10001) →
      (∀o∈E.prior.outcomes,gridOK n (dirs (R n)) o=true) →
      ∀(i : SecondGraph.Dir (R n)) (c : ℤ),
      ((regularGap E (layerAlpha n μ) (layerBeta E) i c:ℚ):ℝ)≤
        2*max ((εn n*(layerAlpha n μ)^2:ℚ):ℝ) (gapAtOrder n E.height 4)+
        (24+16*((angleSet n).card:ℝ))*(4*(W E.height:ℝ))^4/(n:ℝ) := by
  have lr : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [paper_pattern, lr.eventually_ge_atTop 400000] with n pat large
  intro E μ mp μn s1 rH sl law support i c
  have rank : 4≤R n := by
    apply Nat.le_floor
    change (4:ℝ)≤Real.log (n:ℝ)/100000
    change 400000≤Real.log (n:ℝ) at large
    linarith only [large]
  have np : 0<(n:ℚ):=by exact_mod_cast E.nonempty
  have nr : 0<(n:ℝ):=by exact_mod_cast E.nonempty
  have hs : 0≤E.threshold := by exact_mod_cast (Real.rpow_nonneg nr.le _).trans sl
  let α:=layerAlpha n μ
  let β:=layerBeta E
  have joint:=pat E.window E.nonempty E.prior μ E.height E.threshold E.height_pos mp μn s1 rH sl E.degree_lo E.degree_hi law support
  have col : OneColumnBound E α β := by
    intro I p ni oi oq sep size axis
    let Q : List (FirstLineGraph.Site n):=[p]
    have g:=joint I Q ni (by simp [Q]) (by simp [Q]) oi oq (by simpa [Q] using sep) (by simpa [Q] using size)
      (by simpa only [Q,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty] using axis)
    simpa only [Q,List.map_cons,List.map_nil,List.length_cons,List.length_nil,Nat.zero_add,pow_one,
      α,β,layerAlpha,layerBeta,Experiment.law,gapAtOrder] using g
  have cap : 3≤(B n)^10001 := by
    have num:=E.window.rank
    have b : 3≤B n :=by nlinarith only [num,rank]
    exact b.trans (Nat.le_self_pow (by decide : 10001≠0) _)
  have ap : 0≤α ∧ α≤1 := ⟨mul_nonneg np.le mp.le,μn⟩
  have bet := beta_upper E.window E.nonempty E.height E.threshold E.height_pos hs E.degree_lo E.degree_hi
  have bp : 0≤β ∧ β≤1 := ⟨bet.2.1,by exact_mod_cast bet.2.2.trans (sub_le_self _ (by positivity))⟩
  have εp : 0≤εn n ∧ εn n≤1 := by
    have lower : (1:ℚ)<B n :=by exact_mod_cast (show 1<B n by have:=E.window.base;omega)
    exact ⟨zpow_nonneg (Nat.cast_nonneg _) _,(zpow_lt_one_of_neg₀ lower (by decide : (-51000:ℤ)<0)).le⟩
  have src : SourceLaw E.prior (gridOK n (dirs (R n))) (α/n) (εn n) ((B n)^10001) := by
    simpa [α,layerAlpha,ne_of_gt np] using law
  exact shared_rate_of_column E α β (εn n) rank _ cap hs ap bp εp src support col i c

end
end NoFourCircle.ThirdLayer.PopulationTransfer
