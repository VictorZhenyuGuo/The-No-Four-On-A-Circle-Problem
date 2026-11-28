import NoFourOnACircleV3_3_HostThirdPartnerLoad
import NoFourOnACircleV3_3_HostThirdTrials
import NoFourOnACircleV3_2_WeightCaps

/-! # Global compensation and response caps for actual hosts -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open ThirdLayer.SquareReference FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale SpecialRanks HostKernel HostAxisMass PaperPattern.Rejection
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem ordinary_occupancy_identity (D : Data) (w : LoadWindow D) (i : SecondGraph.Dir (R D.n)) (s : ℤ)
    (sp : special (direction (R D.n) i)=false) :
    D.occupancy (commonAxis i s)=D.α*D.β*D.model.pairDensity (commonAxis i s) := by
  unfold Data.occupancy
  have one g (hg : g∈reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (R D.n)) (commonAxis i s)) :=
    ordinary_axis_kernel D w.window.positiveR i sp s g hg
  simp_rw [Finset.sum_congr rfl (fun g hg=>congrArg (fun x:ℚ=>(D.α/D.n)*(D.β/D.n)*x) (one g hg))]
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul]
  change _=D.α*D.β*(_/(D.n:ℚ)^2)
  ring

theorem compensate_uniform (D : Data) (w : LoadWindow D) (a : Axis) :
    0≤D.model.compensate a ∧ D.model.compensate a≤3 := by
  let t:=max (1-D.occupancy a) (D.prefactor*D.projected a)
  have xl : 1-D.occupancy a≤t := le_max_left ..
  have xr : D.prefactor*D.projected a≤t := le_max_right ..
  let B:=reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (R D.n)) a
  have lower : 1/3≤t := by
    by_cases non : B.Nonempty
    · obtain ⟨i,s,ax⟩ := represented (non.mono (reflected_subset D a))
      let d:=direction (R D.n) i
      have hd : d∈D.model.dirs := List.get_mem ..
      cases sp:special d with
      | false=>
        have den : D.model.pairDensity (commonAxis i s)≤1/2 :=
          (ordinary_pair_cap D w.positive i s sp).trans (ordinary_pair_cap_half D w.large d hd sp)
        have ab : D.α*D.β≤1 := (mul_le_mul w.first.2 w.second.2 w.second.1 zero_le_one).trans_eq (one_mul _)
        have dn : 0≤D.model.pairDensity (commonAxis i s) := by change 0≤(_ :ℕ)/(D.n:ℚ)^2;positivity
        have occ := (mul_le_of_le_one_left dn ab).trans den
        rw [←ordinary_occupancy_identity D w i s sp,←ax] at occ
        linarith only [occ,xl]
      | true=>
        have hm := (model_special_order D w.window.positiveR).mem_iff.mp (List.mem_filter.mpr ⟨hd,sp⟩)
        obtain ⟨e,_,eq⟩ := List.mem_map.mp hm
        have de : point d=dir e := (congrArg point eq).symm
        obtain ⟨g,hg⟩ := non
        have pts := (mem_pairs ..).mp hg
        have p := (mem_sites D _).mp (List.mem_toFinset.mp pts.1)
        have q := (mem_sites D _).mp (List.mem_toFinset.mp pts.2.1)
        have pair := (MomentVacancy.pair_character i s _ _ p.1 q.1).mpr
          ⟨fun same=>pts.2.2.1 (point_inj same.symm),pts.2.2.2.2.trans ax⟩
        have real := ReflectionCount.pair_mem pair
        have along : parallel (dir e) (point g.1) (point g.2) := by
          have z:=real.2.2.2.1
          change parallel (point d) (point g.2) (point g.1) at z
          rw [de] at z
          unfold parallel at z ⊢
          linarith
        have hp : point g.1∈allowed D.n D.host := List.mem_filter.mpr ⟨p.1,decide_eq_true p.2⟩
        have hq : point g.2∈line D.n D.host (dir e) (point g.1) := (mem_line ..).mpr ⟨q.1,along,q.2⟩
        obtain ⟨z,_,polar⟩ := host_polar_label D e _ _ hp hq
        have axis := host_physical_bisector D w.window.positiveR e _ _ p.1 hq
          (fun same=>pts.2.2.1 (point_inj same.symm))
        rw [polar] at axis
        have actual : a=Pools.axis (dir e) (SpecialProjection.label D.n e z) := pts.2.2.2.2.symm.trans axis
        have dom:=projected_dominates D w.positive w.window.positiveR w.width w.first w.second e z
        rw [←actual] at dom
        have nonneg:=occupancy_nonnegative D w.width w.first.1 w.second.1 a
        have f:=prefactor_and_mass D w.density (density_bounds D).2
        have half:=mul_le_mul f.1 dom nonneg w.prefactor.1
        nlinarith only [half,xl,xr]
    · have empty:=Finset.not_nonempty_iff_eq_empty.mp non
      have occ : D.occupancy a=0 := by change (∑g∈B,_)=0;rw [empty,Finset.sum_empty]
      linarith only [occ,xl]
  have positive : 0<t := by linarith only [lower]
  exact ⟨div_nonneg zero_le_one positive.le,(div_le_iff₀ positive).mpr (by linarith only [lower])⟩

/-- The actual host model has the same uniform local coefficient budget. -/
theorem response_cap (D : Data) (w : LoadWindow D) (d p : Site) (F : LineRecords.Record Site) :
    0≤D.model.response d p F false none ∧ |D.model.response d p F false none|≤9*D.H := by
  have cap:=factor_special D.model d p F D.H (by linarith only [w.width])
    (model_kernel_bounds D w.width d p) (compensate_uniform D w)
  refine ⟨cap.1,(abs_of_nonneg cap.1).le.trans (cap.2.trans ?_)⟩
  split <;> linarith only [w.width]

end
end NoFourCircle.HostThird
