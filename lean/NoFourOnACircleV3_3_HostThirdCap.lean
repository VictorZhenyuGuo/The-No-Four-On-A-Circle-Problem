import NoFourOnACircleV3_3_HostThirdLineMean

/-! # The actual dense-host cap and its exact defect -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open FirstSource FirstDirections RootTestGeometry RootTestVariance
open JointPattern.Grid HostKernel HostAxisMass SpecialRanks PaperPattern.Rejection
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem occupancy_nonnegative (D : Data) (hh : 2 < D.H)
    (aa : 0≤D.α) (bb : 0≤D.β) (a : Axis) : 0≤D.occupancy a := by
  apply Finset.sum_nonneg
  intro g _
  apply mul_nonneg (mul_nonneg (div_nonneg aa (Nat.cast_nonneg _)) (div_nonneg bb (Nat.cast_nonneg _)))
  have product (xs : List ℚ) (ok : ∀x∈xs,0≤x) : 0≤xs.prod := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      exact mul_nonneg (ok x (by simp)) (ih (fun y hy=>ok y (by simp [hy])))
  apply product
  intro x hx
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
  split
  · exact (host_kernel_bounds D.n D.host hh _ _ _).1
  · norm_num

theorem partner_lower (D : Data) (np : 0<D.n) (hh : 2<D.H)
    (aa : 0≤D.α ∧ D.α≤1) (bb : 0≤D.β ∧ D.β≤1)
    (d p q : GridPoint) (nz : d.x≠0 ∨ d.y≠0) :
    D.α*D.β*kernel D.n D.host D.H d p q ≤ D.partnerDensity d p q := by
  let L := line D.n D.host d p
  have nr : (0:ℚ)<D.n := Nat.cast_pos.mpr np
  have len : (L.length:ℚ)/(D.n:ℚ)≤1 := (div_le_one nr).mpr (by
    exact_mod_cast (line_length_le D.n D.host d p).trans (line_choice_count p d nz))
  have prod := mul_nonneg aa.1 bb.1
  have coef : D.α*D.β ≤ D.α+D.β-D.α*D.β*((L.length:ℚ)/D.n) := by
    have a := mul_le_of_le_one_right aa.1 bb.2
    have b := mul_le_of_le_one_left bb.1 aa.2
    have c := mul_le_of_le_one_right prod len
    linarith
  have j : 0≤sumF L (fun v => kernel D.n D.host D.H d p v * kernel D.n D.host D.H d v q)/(L.length:ℚ) := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (host_kernel_bounds D.n D.host hh _ _ _).1 (host_kernel_bounds D.n D.host hh _ _ _).1
  exact (mul_le_mul_of_nonneg_right coef (host_kernel_bounds D.n D.host hh _ _ _).1).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg prod (div_nonneg (Nat.cast_nonneg _) nr.le)) j))

theorem projected_dominates (D : Data) (np : 0<D.n) (rp : 1≤PaperScale.R D.n) (hh : 2<D.H)
    (aa : 0≤D.α ∧ D.α≤1) (bb : 0≤D.β ∧ D.β≤1) (e : Key) (s : ℤ) :
    D.occupancy (Pools.axis (dir e) (SpecialProjection.label D.n e s)) ≤
      D.projected (Pools.axis (dir e) (SpecialProjection.label D.n e s)) := by
  apply (occupancy_le_projection D rp hh aa.1 bb.1 e s).trans
  rw [projected_block]
  unfold kernelProjection
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold sumF
  rw [←List.sum_map_mul_left]
  apply List.sum_le_sum
  intro p hp
  rw [←List.sum_map_mul_left]
  apply List.sum_le_sum
  intro q hq
  split
  · exact partner_lower D np hh aa bb _ _ _ (dir_nonzero e)
  · simp

def lostGate (D : Data) (a : Axis) : ℚ := 1-D.model.compensate a*(1-D.occupancy a)

theorem label_charge (D : Data) (np : 0<D.n) (positive : 0<D.density)
    (rp : 1≤PaperScale.R D.n) (hh : 2<D.H)
    (aa : 0≤D.α ∧ D.α≤1) (bb : 0≤D.β ∧ D.β≤1) (e : Key) (s : ℤ)
    (trial : D.occupancy (Pools.axis (dir e) (SpecialProjection.label D.n e s))≤1) :
    let a := Pools.axis (dir e) (SpecialProjection.label D.n e s)
    0≤lostGate D a ∧ D.prefactor*D.projected a*lostGate D a =
      max (D.prefactor*D.projected a+D.occupancy a-1) 0 := by
  intro a
  have dom := projected_dominates D np rp hh aa bb e s
  have nn := occupancy_nonnegative D hh aa.1 bb.1 a
  have f := (prefactor_and_mass D positive (density_bounds D).2).1
  have cap := dense_vacancy_cap D.prefactor (D.occupancy a) (D.projected a) f nn trial dom
  have ident : lostGate D a=1-(1-D.occupancy a)/denseCapDen D.prefactor (D.occupancy a) (D.projected a) := by
    unfold lostGate Data.model
    ring
  rw [ident]
  refine ⟨?_,dense_vacancy_defect _ _ _ f nn trial dom⟩
  have b := cap.2.2.2.2.1
  rw [one_div,←div_eq_mul_inv] at b
  linarith

end
end NoFourCircle.HostThird
