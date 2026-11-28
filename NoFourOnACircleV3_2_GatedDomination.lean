import NoFourOnACircleV3_2_GatedRecordResidual
import NoFourOnACircleV3_2_SquareGates

namespace NoFourCircle.FrozenLine.Local
open RootTestVariance RootTestGeometry FirstSource TwoColourPopulation PaperScale RegularDensity ThirdLayer.PopulationTransfer ThirdLayer.LocalProbeLoss MomentVacancy ThirdLayer
noncomputable section
attribute [local instance] Classical.propDecidable

theorem vacancy_domination {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n)
    (u : ∀i,Entry (r i)) (A : Finset Axis) :
    0≤vacancyMass E (oldMarks r u) (newMarks r u) A ∧ vacancyMass E (oldMarks r u) (newMarks r u) A≤trueEntry E r u:=by
  let M:=asExperiment E
  let I:=oldMarks r u;let Q:=newMarks r u
  let weight (j : M.law.Ω):=M.law.mass j*markMask M I Q j
  let v (j : M.law.Ω) (a : Axis):=ThirdLayer.vacancy (heavyB (R n)) (M.first j) (M.second j) a
  have base (j) : 0≤weight j:=mul_nonneg (M.law.nonneg j) (by unfold markMask;split <;> norm_num)
  have pos j a : 0≤ v j a:=by change 0≤ThirdLayer.vacancy _ _ _ _;unfold ThirdLayer.vacancy;split <;> norm_num
  have ub j a : v j a≤1:=by change ThirdLayer.vacancy _ _ _ _≤1;unfold ThirdLayer.vacancy;split <;> norm_num
  have eq : (∑j∈M.atoms,weight j)=trueEntry E r u:=by
    unfold trueEntry Construction.prob Population.average Experiment.atoms
    rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro j _
    let X:=totalFirst (patternBlocks r u);let Y:=totalSecond (patternBlocks r u)
    have char (X o : List GridPoint) : occurs X o=if (X.map loc).toFinset⊆(o.map loc).toFinset then 1 else 0:=by
      have h:=occurs_list (X.map loc) o;rwa [List.map_map,show point ∘ loc=id from rfl,List.map_id] at h
    by_cases h : 0<M.law.mass j
    · rw [if_pos h]
      change M.law.mass j*markMask M I Q j=M.law.mass j*(occurs X (M.law.outcome j).1*occurs Y (M.law.outcome j).2)
      rw [char,char];unfold markMask
      change M.law.mass j*(if (X.map loc).toFinset⊆(M.first j).toFinset ∧ (Y.map loc).toFinset⊆(M.second j).toFinset then 1 else 0)=
        M.law.mass j*((if (X.map loc).toFinset⊆(M.first j).toFinset then 1 else 0)*(if (Y.map loc).toFinset⊆(M.second j).toFinset then 1 else 0))
      split_ifs <;> simp_all
    · have zero:=le_antisymm (not_lt.mp h) (M.law.nonneg j)
      change (if 0<M.law.mass j then _ else 0)=M.law.mass j*_
      rw [if_neg h,zero,zero_mul]
  change 0≤∑j∈M.atoms,weight j*(∏a∈A,v j a) ∧ (∑j∈M.atoms,weight j*(∏a∈A,v j a))≤trueEntry E r u
  constructor
  · exact Finset.sum_nonneg (fun j _=>mul_nonneg (base j) (Finset.prod_nonneg (fun a _=>pos j a)))
  · rw [←eq];apply Finset.sum_le_sum;intro j _
    exact mul_le_of_le_one_right (base j) (Finset.prod_le_one (fun a _=>pos j a) (fun a _=>ub j a))

end
end NoFourCircle.FrozenLine.Local
