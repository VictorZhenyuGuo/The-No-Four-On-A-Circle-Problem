import NoFourOnACircleV3_2_MomentDiscrepancies

/-! # The zeroth vacancy moment for every admissible or empty resource -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstDirections PaperScale PopulationTransfer BandwidthImplementation LocalProbeLoss
noncomputable section

def vacancyMoment {c n} (E : Construction c n) (a : Axis) : ℚ :=
  E.population.average (fun o=>vacancy (model E).heavy (o.1.map loc) (o.2.map loc) a)

theorem all_axis_vacancy {c n} (E : Construction c n) (v : vacancyComparison E) (a : Axis) :
    |(vacancyMoment E a:ℝ)-(1-((model E).occupancy a:ℝ))|≤(realWidth c n)^(-20:ℝ) := by
  by_cases hit : (physicalBase n a).Nonempty
  · obtain ⟨i,s,rfl⟩:=represented hit
    unfold vacancyMoment
    rw [heavy_eq (model E) (n:=n) rfl]
    exact v i s
  · have es : physicalBase n a=∅:=Finset.not_nonempty_iff_eq_empty.mp hit
    have occ : (model E).occupancy a=0 := by change (∑g∈physicalBase n a,_)=0;rw [es,Finset.sum_empty]
    have none : reflectedPairs (grid n) (model E).heavy a=∅:=by
      rw [heavy_eq (model E) (n:=n) rfl];exact es
    let X:=asExperiment E
    have every (j : E.population.Ω) : vacancy (model E).heavy (X.first j) (X.second j) a=1 :=by
      have h:=physical_history X (model E) rfl E.support j
      rw [←eval_vacancy (grid n) _ _ _ _ h.first h.second (h.axes a)]
      simp [vacancyPoly,occupancyPoly,none,neg,scalar_eval]
    have unit : vacancyMoment E a=1 :=by
      calc
        _ = ∑j,E.population.mass j*(vacancy (model E).heavy (X.first j) (X.second j) a) :=rfl
        _ = ∑j,E.population.mass j :=Finset.sum_congr rfl (fun j _=>by rw [every,mul_one])
        _ = 1 :=E.population.total
    rw [unit,occ];simp only [Rat.cast_one,Rat.cast_zero,sub_zero,sub_self,abs_zero]
    exact Real.rpow_nonneg (Real.exp_pos _).le _

end
end NoFourCircle.ThirdLayer.SquareReference
