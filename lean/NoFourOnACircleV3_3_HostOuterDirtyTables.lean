import NoFourOnACircleV3_3_HostOuterPositiveCost
import NoFourOnACircleV3_3_HostOuterEntryGates
import NoFourOnACircleV3_3_HostOuterObstructions

/-! # Actual and independent outer tables that acquire a prohibited incidence -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The signs of every selected obstruction and any two bounded outer weights can
be retained. A new forbidden incidence yields the extra power of n uniformly
after summing over all complete tables extending the compulsory record. -/
theorem dirty_outer_budget {c n host} (E : HostPopulation.Construction c n host) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(HostTransfer.modelData E).occupancy a ∧ (HostTransfer.modelData E).occupancy a≤1)
    {p q U V} (P : @Table (R n) n host p q U V) (clean : CleanDemands (demands n host p q U V P))
    (rank : 2*Fintype.card (Slots p q U V)≤R n) (Y : Finset (Table n host p q U V))
    (ext : ∀F∈Y,extendsRecord P F) (bad : ∀F∈Y,¬CleanDemands (demands n host p q U V F))
    (T : List (Selector (R n))) (A : Table n host p q U V→List Axis) (v w : Table n host p q U V→ℚ) (K : ℚ) (K0 : 0≤K)
    (av : ∀F∈Y,|v F|≤K) (aw : ∀F∈Y,|w F|≤K) :
    let m:=Fintype.card (Slots p q U V);let s:=prescribed (demands n host p q U V P)
    let d:=(SecondGeometry.directions (R n)).card
    ∑F∈Y,(|v F*signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F)|+
      |w F*(tableLaw E F*signedLeaves F (modelVacancies E) T (A F))|)≤
      (K*2^T.length)*(((m+familyCount m s d:ℕ):ℚ)*((actualRate E.H m s+referenceRate E.H m)/(n:ℚ)^(s+1))) := by
  intro m s d
  let D:=demands n host p q U V P
  have cunit (F) (hF : F∈Y) : |coefficient D F|=1:=extension_unit P F (ext F hF)
  have non (F) (hF : F∈Y) : coefficient D F≠0:=by
    intro z;have h:=cunit F hF;rw [z,abs_zero] at h;norm_num at h
  have geom:=positive_obstruction_budget E D (demands_heavy n host p q U V P) clean α β rank Y non bad
  have pos : 0≤K*(2:ℚ)^T.length:=mul_nonneg K0 (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left geom pos)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum;intro F hF
  have cap:=signed_outer_caps E α β trial P F T (A F)
  have t0 : 0≤trueEntry E D F:=by rw [cylinder];exact Finset.sum_nonneg (fun i _=>by split <;> first | exact E.population.nonneg i | exact le_rfl)
  have f0 : 0≤formalEntry E.α E.β E.H D F:=(table_formal_entry E α β P F).1.trans (table_formal_entry E α β P F).2
  have one:=mul_le_mul (av F hF) cap.1 (abs_nonneg _) K0
  have two:=mul_le_mul (aw F hF) cap.2 (abs_nonneg _) K0
  have identify : pairWeight E D F=trueEntry E D F+formalEntry E.α E.β E.H D F:=by
    simp only [pairWeight,abs_mul,cunit F hF,one_mul,abs_of_nonneg t0,abs_of_nonneg f0]
  rw [identify,abs_mul (v F) _,abs_mul (w F) _]
  exact (add_le_add one two).trans_eq (by ring)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
