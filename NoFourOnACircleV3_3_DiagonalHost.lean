import NoFourOnACircleV3_3_DiagonalOverview

namespace NoFourCircle.DiagonalOverview
open scoped BigOperators
open JointPattern.Grid RootTestGeometry AxisAssignments.AllLine FirstSource
open TwoColourPopulation PaperPattern RegularDensity CyclicProjection RootTestVariance
open SecondGeometry FirstDirections
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def hostExpectedOld {c n} (E : HostPopulation.Construction c n (ThirdLayer.HostGenericTransfer.squareHost n)) : ℚ :=
  E.population.average (fun o=>(oldChords n o.1 o.2:ℚ))

theorem host_expected_old_identity {c n} (E : HostPopulation.Construction c n (ThirdLayer.HostGenericTransfer.squareHost n)) :
    hostExpectedOld E=∑k∈keys n,∑i∈Finset.range k.2,∑j∈Finset.range k.2,
      if i=j then 0 else E.prob [site n k i] [site n k j] := by
  unfold hostExpectedOld oldChords Population.average HostPopulation.Construction.prob
  simp only [Population.average,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  by_cases eq : i=j
  · simp [eq]
  · rw [if_neg eq]
    apply Finset.sum_congr rfl;intro o _
    by_cases one : site n k i∈(E.population.outcome o).1 <;>
      by_cases two : site n k j∈(E.population.outcome o).2 <;>
      simp [occurs,eq,one,two]


theorem host_single_pair_bound {c n} (E : HostPopulation.Construction c n (ThirdLayer.HostGenericTransfer.squareHost n)) (law : HostPopulation.PatternLaw E)
    (rank : 2≤PaperScale.R n) {k : Bool × ℕ} (hk : k∈keys n) {i j : ℕ}
    (hi : i<k.2) (hj : j<k.2) (ne : i≠j) :
    |(n:ℝ)^2*(E.prob [site n k i] [site n k j]:ℝ)-
      (E.α:ℝ)*(E.β:ℝ)*(Kline k.2 (halfBand k.2 E.H) ((j:ℤ)-(i:ℤ)):ℝ)|≤
      ThirdLayer.PopulationTransfer.envelope n E.H 2 := by
  have one:=site_on hk hi
  have two:=site_on hk hj
  have apart : site n k i≠site n k j:=fun h=>ne (site_injective n k h)
  have comp:=singletons_compatible (r:=PaperScale.R n) _ _ one two apart
  have bd:=law [site n k i] [site n k j] (by simp) (by simp) (by simpa using rank)
  have cond : PaperCompatible n (PaperScale.R n) [site n k i].toFinset [site n k j].toFinset ∧
      (∀p∈[site n k i],p∈ThirdLayer.HostGenericTransfer.squareHost n) ∧
      (∀p∈[site n k j],p∈ThirdLayer.HostGenericTransfer.squareHost n) := by
    refine ⟨by simpa using comp,?_,?_⟩
    · simpa [ThirdLayer.HostGenericTransfer.squareHost] using one
    · simpa [ThirdLayer.HostGenericTransfer.squareHost] using two
  rw [if_pos cond] at bd
  have kr:=HostRegularDensity.single_column_grid n (ThirdLayer.HostGenericTransfer.squareHost n) E.H (directions (PaperScale.R n)) [site n k i] (site n k j)
    (fun e=>List.mem_toFinset.mpr (dirs_special E.window.positiveR e)) (by simpa using comp.2.1)
  simp only [List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,Finset.prod_singleton] at kr
  rw [HostRegularDensity.special_pair n (ThirdLayer.HostGenericTransfer.squareHost n) E.H _ _ (List.mem_toFinset.mpr one) apart .rising (site_parallel n k j i),
    HostSquareSharpMass.full_kernel,site_kernel hk hj hi E.H] at kr
  simpa only [List.length_cons,List.length_nil,Nat.reduceAdd,pow_one,kr,
    Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
    ThirdLayer.PopulationTransfer.envelope] using bd


theorem host_expected_old_pattern_bound {c n} (E : HostPopulation.Construction c n (ThirdLayer.HostGenericTransfer.squareHost n)) (law : HostPopulation.PatternLaw E)
    (rank : 2≤PaperScale.R n) :
    |(n:ℝ)^2*(hostExpectedOld E:ℝ)-(E.α:ℝ)*(E.β:ℝ)*(kernelOff n E.H:ℝ)|≤
      ((2*(n:ℝ)^3+n)/3)*ThirdLayer.PopulationTransfer.envelope n E.H 2 := by
  rw [host_expected_old_identity]
  unfold kernelOff
  push_cast
  simp_rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑k∈keys n,∑i∈Finset.range k.2,∑j∈Finset.range k.2,
        ThirdLayer.PopulationTransfer.envelope n E.H 2 := by
      apply Finset.sum_le_sum;intro k hk
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum;intro i hi
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum;intro j hj
      by_cases eq : i=j
      · simp only [eq,if_true,Rat.cast_zero,mul_zero,sub_self,abs_zero]
        unfold ThirdLayer.PopulationTransfer.envelope;positivity
      · simpa only [if_neg eq] using host_single_pair_bound E law rank hk (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq
    _=((2*(n:ℝ)^3+n)/3)*ThirdLayer.PopulationTransfer.envelope n E.H 2 := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      simp_rw [←mul_assoc,←pow_two]
      rw [←Finset.sum_mul]
      congr 1
      have h:=congrArg (fun x : ℚ=>(x:ℝ)) (sum_squared_lengths n)
      simpa only [Rat.cast_sum,Rat.cast_pow,Rat.cast_natCast,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] using h


theorem host_expected_old_bound {c n} (E : HostPopulation.Construction c n (ThirdLayer.HostGenericTransfer.squareHost n)) (law : HostPopulation.PatternLaw E)
    (rank : 2≤PaperScale.R n) (ha : 0≤E.α ∧ E.α≤1) (hb : 0≤E.β ∧ E.β≤1) :
    |(hostExpectedOld E:ℝ)/n-2/3|≤ThirdLayer.PopulationTransfer.envelope n E.H 2+
      (E.H:ℝ)/n+1/(3*(n:ℝ)^2)+(2/3)*(1-(E.α:ℝ)*(E.β:ℝ)) := by
  apply scalar_center E.positive E.H E.width _ _ _ _
    (by exact_mod_cast ha) (by exact_mod_cast hb) _ (host_expected_old_pattern_bound E law rank)
  unfold ThirdLayer.PopulationTransfer.envelope;positivity

end
end NoFourCircle.DiagonalOverview
