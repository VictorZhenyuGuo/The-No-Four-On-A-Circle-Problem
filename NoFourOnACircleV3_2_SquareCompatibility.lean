import NoFourOnACircleV3_2_SquareTheorem
import NoFourOnACircleV3_2_ExperimentRates

namespace NoFourCircle.SquareDeletion

/-- Compatibility with the previous release, supplied by the physical experiment. -/
theorem constructed_moment_input (counting : diameterEstimate) : SquareMomentInput:=
  eventual_experiment_of_rates 12800 (deleteCap+1) (by norm_num)
    (by linarith only [scalar_caps.2.2]) (physical_rates (square_saving_of_diameter counting))

end NoFourCircle.SquareDeletion
