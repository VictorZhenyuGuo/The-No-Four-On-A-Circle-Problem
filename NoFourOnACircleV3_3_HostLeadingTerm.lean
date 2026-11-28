import NoFourOnACircleV3_3_HostNaturalRate
import NoFourOnACircleV3_3_HostModelComparison

/-! # The literal minimum in the arbitrary-host statement -/
namespace NoFourCircle.HostTheorem
open HostThird FirstSource PaperScale ThirdLayer.PopulationTransfer
noncomputable section

/-- The list presentation of a host has exactly the density used by the
physical construction. Its ordering is inherited from the square board. -/
theorem list_density {c n} (B : List GridPoint) (sub : B.Sublist (squarePoints n))
    (E : HostPopulation.Construction c n B.toFinset) :
    (HostTransfer.modelData E).density=(B.length:ℚ)/(n:ℚ)^2 := by
  have inside : ∀p∈B.toFinset,p∈squarePoints n:=fun p hp=>sub.subset (List.mem_toFinset.mp hp)
  rw [density_eq (HostTransfer.modelData E) inside]
  have nd : B.Nodup := (gridRows_nodup n 0 n).sublist sub
  change (B.toFinset.card:ℚ)/(n:ℚ)^2=(B.length:ℚ)/(n:ℚ)^2
  rw [List.toFinset_card_of_nodup nd]

theorem dense_leading_term {c n} (B : List GridPoint) (sub : B.Sublist (squarePoints n))
    (E : HostPopulation.Construction c n B.toFinset)
    (positive : 0<(HostTransfer.modelData E).density) :
    ((denseNumerator n B.length:ℕ):ℚ)/(2*n)=
      (2+(HostTransfer.modelData E).prefactor)*(HostTransfer.modelData E).density*n := by
  let D:=HostTransfer.modelData E
  have np : (0:ℚ)<n:=by exact_mod_cast E.positive
  have eq:= (prefactor_and_mass D positive (density_bounds D).2).2.2
  rw [eq,list_density B sub E]
  unfold denseNumerator
  push_cast
  rw [←min_div_div_right (by positivity : (0:ℚ)≤2*n),min_mul_of_nonneg _ _ np.le]
  congr 1 <;> field_simp
  ring

/-- Denominator clearing preserves exactly the minimum in Proposition 8.1. -/
theorem denseNumerator_real_leading (n q : ℕ) (np : 0<n) :
    (denseNumerator n q:ℝ)/(2*n)=
      min (3*((q:ℝ)/(n:ℝ)^2)) (1+3*((q:ℝ)/(n:ℝ)^2)/2)*(n:ℝ) := by
  have pos : (0:ℝ)<n:=by exact_mod_cast np
  unfold denseNumerator
  push_cast
  rw [←min_div_div_right (by positivity : (0:ℝ)≤2*n),min_mul_of_nonneg _ _ pos.le]
  congr 1 <;> field_simp
  ring

end
end NoFourCircle.HostTheorem
