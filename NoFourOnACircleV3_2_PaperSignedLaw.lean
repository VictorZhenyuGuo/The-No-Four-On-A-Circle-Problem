import NoFourOnACircleV3_2_PhysicalLeading
import NoFourOnACircleV3_2_ProbeCost
import NoFourOnACircleV3_2_TwoLayerTheorem

/-! # The actual Section 3 law in the fixed-order expansions of Section 5 -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open TwoColourPopulation FirstLineGraph FirstSource PaperScale FixedOrder PaperPattern
open RootTestVariance RootTestGeometry RowConditional
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A simultaneous signed moment estimate for every bounded-degree polynomial.
The sum on the right evaluates the manuscript's full pinned kernel, with zero
assigned to every incompatible monomial. -/
theorem paper_signed_law {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in Filter.atTop,
    ∃ E : Construction c n, ∀(P : Poly) (k : ℕ), bounded P k → k≤R n →
      let T:=asExperiment E
      ((|(∑i∈T.atoms,T.law.mass i*eval (T.first i) (T.second i) P)-
        predicted P (leading n E.α E.β E.H)|:ℚ):ℝ) ≤ envelope n E.H k*(cost P n:ℝ) := by
  filter_upwards [two_layer_theorem cp] with n found
  obtain ⟨E,_,_,_,_,law⟩:=found
  refine ⟨E,?_⟩
  intro P k size cap
  dsimp only
  rw [eval_mean]
  exact signed_error n P _ _ _ (fun x hx=>physical_leading E law x.first x.second (size x hx) cap)

/-- Every fixed order for either root, with the Section 3 law discharged and
the number of distinct labels charged only once. The input polynomial
contains the bounded number of special or prescribed records. -/
theorem paper_signed_order {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in Filter.atTop,
    ∃ E : Construction c n, ∀(heavy : ThirdLayer.Site→ThirdLayer.Site→Bool)
      (P : Poly) (h : ℕ) (J : List Test), bounded P h → h+3*J.length≤R n →
      (∀t∈J,((TwoAxisRoots.grid n).filter (fun u=>u≠t.root ∧ aligned t.dir t.root u=true)).card≤n) →
      let T:=asExperiment E
      let F:=fixedOrder (TwoAxisRoots.grid n) heavy P J
      ((|(∑i∈T.atoms,T.law.mass i*eval (T.first i) (T.second i) F)-
        predicted F (leading n E.α E.β E.H)|:ℚ):ℝ) ≤
        envelope n E.H (h+3*J.length)*(((((h+3*J.length+2:ℕ):ℝ)^2)^J.length)*(cost P n:ℝ)) := by
  filter_upwards [paper_signed_law cp] with n result
  obtain ⟨E,law⟩:=result
  refine ⟨E,?_⟩
  intro heavy P h J lim cap lengths
  let F:=fixedOrder (TwoAxisRoots.grid n) heavy P J
  have num:=law F _ (fixed_order_degree _ _ _ _ lim J) cap
  have bound:=fixed_order_cost n E.positive heavy P h lim J lengths
  have z : 0≤envelope n E.H (h+3*J.length) := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
  apply num.trans (mul_le_mul_of_nonneg_left _ z)
  simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr bound

end
end NoFourCircle.ThirdLayer.PopulationTransfer
