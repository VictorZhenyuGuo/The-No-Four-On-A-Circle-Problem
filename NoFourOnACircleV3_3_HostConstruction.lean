import NoFourOnACircleV3_3_HostPaperPatternLaw

/-! # Host pattern-law interface for the actual joint population -/
namespace NoFourCircle.HostPopulation
open FirstLineGraph FirstDirections FirstSource SecondGraph SecondGeometry TwoColourPopulation
open PaperScale RootTestVariance RootTestGeometry RowConditional JointPattern.Grid PaperPattern
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Query probability in the one physical host experiment. -/
def Construction.prob {c n host} (E : Construction c n host) (I Q : List GridPoint) :=
  E.population.average (fun o => occurs I o.1 * occurs Q o.2)

/-- Host membership is part of admissibility; reranked kernels enter only
for admissible queries. Inadmissible queries have exactly zero probability. -/
def PatternLaw {c n host} (E : Construction c n host) :=
  ∀ (I Q : List GridPoint), I.Nodup → Q.Nodup → I.length + Q.length ≤ R n →
    if PaperCompatible n (R n) I.toFinset Q.toFinset ∧
        (∀ p ∈ I, p ∈ host) ∧ (∀ p ∈ Q, p ∈ host) then
      ((|(n:ℚ)^(I.length+Q.length)*E.prob I Q -
          E.α^I.length*E.β^Q.length*HostAverage.kernels n host E.H I Q|:ℚ):ℝ) ≤
        (n:ℝ)^(-(2/5):ℝ)*Real.exp (66*(((I.length+Q.length:ℕ):ℝ)+1)*
          Real.log (((E.H:ℝ)+2)*(((I.length+Q.length:ℕ):ℝ)+2)))
    else E.prob I Q = 0

theorem unconditional_empty {n : ℕ} (w : Window n) (hn : 1 ≤ n) (host : Finset GridPoint)
    (L : Law) (H σ : ℚ) (hp : 2 < H)
    (lo : (n:ℝ)^(98/100:ℝ) ≤ (D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ) ≤ 2*n) (I : List GridPoint) :
    (joint w hn host L H σ hp lo hi).average (fun o => occurs I o.1) = inclusion L I := by
  have avg {α} (P : Population α) (c : ℚ) : P.average (fun _ => c) = c := by
    unfold Population.average
    rw [←Finset.sum_mul,P.total,one_mul]
  simp only [joint,bind_average,push_average,avg,prior_average,inclusion]

theorem incompatible_zero {c n host} (E : Construction c n host) (I Q : List GridPoint)
    (impossible : ¬(PaperCompatible n (R n) I.toFinset Q.toFinset ∧
      (∀ p ∈ I, p ∈ host) ∧ (∀ p ∈ Q, p ∈ host))) : E.prob I Q = 0 := by
  unfold Construction.prob Population.average
  apply Finset.sum_eq_zero
  intro k _
  have supp := joint_support E.window E.positive host E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support k
  change E.population.mass k * (occurs I (E.population.outcome k).1 * occurs Q (E.population.outcome k).2) = 0
  simp only [occurs,List.all_eq_true,decide_eq_true_eq]
  by_cases old : ∀ x ∈ I, x ∈ (E.population.outcome k).1
  · have no : ¬∀ x ∈ Q, x ∈ (E.population.outcome k).2 := by
      intro new
      apply impossible
      exact ⟨supp.1.mono (fun _ hx => List.mem_toFinset.mpr (old _ (List.mem_toFinset.mp hx)))
        (fun _ hx => List.mem_toFinset.mpr (new _ (List.mem_toFinset.mp hx))),
        fun x hx => supp.2.2.2.1 x (old x hx), fun x hx => supp.2.2.2.2 x (new x hx)⟩
    simp [no]
  · simp [old]

end
end NoFourCircle.HostPopulation
