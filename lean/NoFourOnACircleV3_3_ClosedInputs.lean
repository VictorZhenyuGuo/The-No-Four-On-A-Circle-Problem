import NoFourOnACircleV3_3_Paper

namespace NoFourCircle.PaperStatements

/-- Both propositions left as mathematical inputs in release 3.2 are now
proved. Neither is an assumption of this declaration. -/
theorem original_inputs_proved : SquareDeletion.diameterEstimate ∧ DenseHostInput :=
  ⟨Arithmetic.diameter_estimate, HostTheorem.dense_host_input⟩

end NoFourCircle.PaperStatements

#print axioms NoFourCircle.PaperStatements.original_inputs_proved
#check @NoFourCircle.PaperStatements.square_rate
#check @NoFourCircle.PaperStatements.rectangle_rate_all_m
#check @NoFourCircle.PaperStatements.rectangle_aspect_limit
#check @NoFourCircle.HostTheorem.host_rate
