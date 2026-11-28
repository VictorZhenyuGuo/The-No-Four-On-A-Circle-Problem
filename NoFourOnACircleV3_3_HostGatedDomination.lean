import NoFourOnACircleV3_3_HostGatedRecords


namespace NoFourCircle.HostFrozenLine.Local
open RootTestVariance RootTestGeometry FirstSource TwoColourPopulation PaperScale HostRegularDensity HostProbe ThirdLayer.PopulationTransfer ThirdLayer.LocalProbeLoss MomentVacancy ThirdLayer
noncomputable section
attribute [local instance] Classical.propDecidable

theorem vacancy_domination {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (u : ∀i,Entry (r i)) (A : Finset Axis) :
    0≤vacancyMass E (oldMarks r u) (newMarks r u) A ∧ vacancyMass E (oldMarks r u) (newMarks r u) A≤trueEntry E r u:=by
  let I:=oldMarks r u;let Q:=newMarks r u
  let weight (j : E.population.Ω):=E.population.mass j*markMask E I Q j
  let v (j : E.population.Ω) (a : Axis):=ThirdLayer.vacancy (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j) a
  have base (j) : 0≤weight j:=mul_nonneg (E.population.nonneg j) (by unfold HostProbe.markMask;split <;> norm_num)
  have pos j a : 0≤ v j a:=by change 0≤ThirdLayer.vacancy _ _ _ _;unfold ThirdLayer.vacancy;split <;> norm_num
  have ub j a : v j a≤1:=by change ThirdLayer.vacancy _ _ _ _≤1;unfold ThirdLayer.vacancy;split <;> norm_num
  have eq : (∑j∈(HostTransfer.atoms E),weight j)=trueEntry E r u:=by
    unfold trueEntry HostPopulation.Construction.prob Population.average HostTransfer.atoms
    rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro j _
    let X:=totalFirst (patternBlocks r u);let Y:=totalSecond (patternBlocks r u)
    have char (X o : List GridPoint) : occurs X o=if (X.map loc).toFinset⊆(o.map loc).toFinset then 1 else 0:=by
      have h:=occurs_list (X.map loc) o;rwa [List.map_map,show point ∘ loc=id from rfl,List.map_id] at h
    by_cases h : 0<E.population.mass j
    · rw [if_pos h]
      change E.population.mass j*markMask E I Q j=E.population.mass j*(occurs X (E.population.outcome j).1*occurs Y (E.population.outcome j).2)
      rw [char,char];unfold HostProbe.markMask
      change E.population.mass j*(if (X.map loc).toFinset⊆(HostTransfer.first E j).toFinset ∧ (Y.map loc).toFinset⊆(HostTransfer.second E j).toFinset then 1 else 0)=
        E.population.mass j*((if (X.map loc).toFinset⊆(HostTransfer.first E j).toFinset then 1 else 0)*(if (Y.map loc).toFinset⊆(HostTransfer.second E j).toFinset then 1 else 0))
      split_ifs <;> simp_all
    · have zero:=le_antisymm (not_lt.mp h) (E.population.nonneg j)
      change (if 0<E.population.mass j then _ else 0)=E.population.mass j*_
      rw [if_neg h,zero,zero_mul]
  change 0≤∑j∈(HostTransfer.atoms E),weight j*(∏a∈A,v j a) ∧ (∑j∈(HostTransfer.atoms E),weight j*(∏a∈A,v j a))≤trueEntry E r u
  constructor
  · exact Finset.sum_nonneg (fun j _=>mul_nonneg (base j) (Finset.prod_nonneg (fun a _=>pos j a)))
  · rw [←eq];apply Finset.sum_le_sum;intro j _
    exact mul_le_of_le_one_right (base j) (Finset.prod_le_one (fun a _=>pos j a) (fun a _=>ub j a))

end
end NoFourCircle.HostFrozenLine.Local
