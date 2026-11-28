import NoFourOnACircleV3_3_PaperSquareTheorem
import NoFourOnACircleV3_3_HostTheorem
import NoFourOnACircleV3_3_ArithmeticDiameterTheorem
import NoFourOnACircleV3_3_SectionSeven
import NoFourOnACircleV3_3_ChordLengths

/-! # Closed endpoints for the manuscript's square and arbitrary-host results

The original diameter and arbitrary-host propositions are proved internally.
No counting, moment-transfer or dense-host premise is an argument below.
-/
namespace NoFourCircle.PaperStatements
noncomputable section

theorem arbitrary_host : DenseHostInput := HostTheorem.dense_host_input

theorem rectangle_rate : RectangleRate := rectangle_of_dense_host arbitrary_host

theorem rectangle_asymptotic : RectangleAsymptotic :=
  rectangle_asymptotic_of_dense_host arbitrary_host

theorem empty_rows : EmptyRowLimitStatement := empty_row_limit_of_dense arbitrary_host

theorem forbidden_sites_rate : MaskRateStatement := mask_rate_of_dense arbitrary_host

theorem high_density_forbidden_sites : HighDensityMaskRate :=
  high_density_mask_rate_of_dense arbitrary_host

theorem forbidden_sites_deficit : MaskDeficitLimit := mask_deficit_limit_of_dense arbitrary_host

theorem diameter_counting : SquareDeletion.diameterEstimate := Arithmetic.diameter_estimate

end
end NoFourCircle.PaperStatements
