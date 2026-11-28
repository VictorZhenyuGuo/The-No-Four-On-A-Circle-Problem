import NoFourOnACircleV3_3_HostThirdAxisCapacity
import NoFourOnACircleV3_3_HostHistory
import NoFourOnACircleV3_2_ThirdLoads

/-! # Actual host weights on the third-layer geometric graph -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open ThirdLayer.SquareReference FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale ThirdGraph FractionalClipping
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 1024

theorem actual_scaled (D : Data) (S T : List Site) (p : Site) :
    D.actual S T p=2*D.prefactor*D.model.actual S T p := by
  unfold Data.actual Model.actual ThirdLayer.weight
  split <;> simp_all [Data.raw]

theorem actual_bounds (D : Data) (w : LoadWindow D) (S T : List Site) (p : Site) (hp : p∈D.sites) :
    0≤D.actual S T p ∧ D.actual S T p≤(2:ℚ)^513*(9*D.H)^4 := by
  have cap := actual_weight_cap D.model S T p D.H ((2:ℚ)^512)
    (by linarith only [w.width]) (specials_four (R D.n))
    (fun d _=>model_kernel_bounds D w.width d p) (compensate_uniform D w)
    (model_denominator D w.window w.positive w.first w.second p hp)
  have nn : 0≤D.model.actual S T p := by
    unfold Model.actual ThirdLayer.weight
    split
    · rfl
    · unfold Model.raw
      apply div_nonneg _ (mul_nonneg (by norm_num) (model_G_positive D w.window w.positive w.first w.second p hp).le)
      generalize D.model.dirs=ds
      induction ds with
      | nil=>norm_num [Nibble.product]
      | cons d ds ih=>exact mul_nonneg (response_cap D w d p _).1 ih
  rw [actual_scaled]
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) w.prefactor.1) nn,?_⟩
  have scale : 2*D.prefactor≤2 := by linarith only [w.prefactor.2]
  have bound := mul_le_mul scale ((le_abs_self _).trans cap) nn (by norm_num : (0:ℚ)≤2)
  exact bound.trans_eq (by rw [pow_succ'];ring)

/-- The host mask is part of the actual weight, not an auxiliary support premise. -/
def Data.masked (D : Data) (S T : List Site) (p : Site) : ℚ :=
  if p∈D.sites then D.actual S T p else 0

def Data.graphRaw (D : Data) (S T : List Site) (p : FirstLineGraph.Site D.n) : ℚ :=
  D.masked S T (coordinates p)

def Data.graphBase (D : Data) (S T : List Site) : List (FirstLineGraph.Site D.n) :=
  (List.finRange (D.n*D.n)).filter (fun p=>decide (D.graphRaw S T p≠0))

theorem graph_base_nodup (D : Data) (S T : List Site) : (D.graphBase S T).Nodup :=
  (List.nodup_finRange _).filter _

theorem graph_raw_bounds (D : Data) (w : LoadWindow D) (S T : List Site) (p : FirstLineGraph.Site D.n) :
    0≤D.graphRaw S T p ∧ D.graphRaw S T p≤(2:ℚ)^513*(9*D.H)^4 := by
  unfold Data.graphRaw Data.masked
  split
  · exact actual_bounds D w S T _ ‹_›
  · exact ⟨le_rfl,by positivity⟩

theorem graph_base_host (D : Data) (S T : List Site) (p : FirstLineGraph.Site D.n)
    (hit : p∈D.graphBase S T) : coordinates p∈D.sites := by
  have nz:=of_decide_eq_true (List.mem_filter.mp hit).2
  unfold Data.graphRaw Data.masked at nz
  split at nz
  · assumption
  · contradiction

theorem graph_base_support (D : Data) (S T : List Site) (p : FirstLineGraph.Site D.n)
    (hit : p∈D.graphBase S T) : coordinates p∉S++T ∧
      ∀a,requiresAxis D.model.heavy (S++T) (coordinates p) a→¬occupied D.model.heavy S T a := by
  have nz:=of_decide_eq_true (List.mem_filter.mp hit).2
  unfold Data.graphRaw Data.masked at nz
  rw [if_pos (graph_base_host D S T p hit)] at nz
  unfold Data.actual ThirdLayer.weight at nz
  split at nz
  · contradiction
  · grind

end
end NoFourCircle.HostThird
