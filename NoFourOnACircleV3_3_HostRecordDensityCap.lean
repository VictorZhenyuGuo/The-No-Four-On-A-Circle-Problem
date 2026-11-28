import NoFourOnACircleV3_3_HostThirdReferenceTailBounds
import NoFourOnACircleV3_3_HostOrdinaryTableProduct

/-! # Uniform density of an actual host line record -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer SquareReference
noncomputable section

theorem density_cap {c n host} (E : HostPopulation.Construction c n host) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (b : Direction) (hb : b∈(HostTransfer.modelData E).model.dirs) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    |(HostTransfer.modelData E).model.recordDensity b x F|≤E.H := by
  let m:=(HostTransfer.modelData E).model
  have l:=HostThird.model_lambda (HostTransfer.modelData E) E.positive b x hb
  have prod (a : ℚ) (h : 0≤a ∧ a≤1) : 0≤a*m.lambda b x ∧ a*m.lambda b x≤1:=
    ⟨mul_nonneg h.1 l.1,(mul_le_mul h.2 l.2 l.1 zero_le_one).trans_eq (one_mul 1)⟩
  have skip (a : ℚ) (h : 0≤a ∧ a≤1) : |1-a*m.lambda b x|≤1 := by
    have t:=prod a h
    rw [abs_of_nonneg (sub_nonneg.mpr t.2)]; linarith only [t.1]
  have a1 : |E.α|≤1:=(abs_of_nonneg α.1).le.trans α.2
  have b1 : |E.β|≤1:=(abs_of_nonneg β.1).le.trans β.2
  have h1 : 1≤E.H:=by linarith only [E.width]
  have mulOne {c d : ℚ} (a : |c|≤1) (b : |d|≤1) : |c*d|≤1:=by rw [abs_mul];exact (mul_le_mul a b (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  cases F with
  | empty=>exact (mulOne (skip _ α) (skip _ β)).trans h1
  | first u=>exact (mulOne a1 (skip _ β)).trans h1
  | second v=>exact (mulOne b1 (skip _ α)).trans h1
  | both u v=>
    have ker : |m.K b u v|≤E.H:=by
      have cap:=HostThird.model_kernel_bounds (HostTransfer.modelData E) E.width b u v
      exact (abs_of_nonneg cap.1).le.trans cap.2
    change |(E.α*E.β)*m.K b u v|≤_
    rw [abs_mul]
    exact (mul_le_mul (mulOne a1 b1) ker (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
