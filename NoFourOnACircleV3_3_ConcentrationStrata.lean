import NoFourOnACircleV3_3_ConcentrationCounts

/-! # Second moments grouped by actual geometric overlap strata

The bounds below are finite, quantitative statements about the constructed law.
The cardinalities are defined directly from the supplied geometric family, so
none is an assumed moment or an assumed probability law.
-/
namespace NoFourCircle.DeletionConcentration
open TwoColourPopulation PaperScale ThirdLayer.SquareReference
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def patternBudget {c n} (E : Construction c n) (both : Bool) (k : ℕ) (regular : Bool) : ℝ :=
  if both then
    if regular then
      (((E.α:ℝ)+(E.β:ℝ))^k + 2^k*ThirdLayer.PopulationTransfer.envelope n E.H k)/(n:ℝ)^k
    else 4*(2*(SecondGraph.W E.H:ℝ)/(n:ℝ))^k
  else ((E.α:ℝ)^k + ThirdLayer.PopulationTransfer.envelope n E.H k)/(n:ℝ)^k

theorem inclusion_budget {c n} (E : Construction c n) (law : PatternLaw E)
    (w : MomentPaperWindow E) (both : Bool) (V : Finset GridPoint)
    (small : V.card ≤ 80) (rank : V.card ≤ R n) :
    (inclusion E both V:ℝ) ≤ patternBudget E both V.card (decide (noSpecial V)) := by
  have np : (0:ℝ)<n := by exact_mod_cast E.positive
  cases both
  · unfold patternBudget
    simp only [Bool.false_eq_true,if_false]
    apply (le_div_iff₀ (pow_pos np _)).mpr
    have bound := first_pattern_upper E law w.first.1 V rank
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,mul_comm] using bound
  · by_cases regular : noSpecial V
    · unfold patternBudget
      simp only [if_true,decide_eq_true regular]
      apply (le_div_iff₀ (pow_pos np _)).mpr
      have bound := nonspecial_union_upper E law w.first.1 w.second.1 V rank regular
      simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,mul_comm] using bound
    · unfold patternBudget
      simp only [if_true,decide_eq_false regular,Bool.false_eq_true,if_false]
      exact_mod_cast inclusion_coarse E w V small

/-- A pair is tagged by its number of distinct sites and whether its union has
no special chord. The ordered-pair multiplicity is retained. -/
def pairTag (p : Finset GridPoint × Finset GridPoint) : ℕ × Bool :=
  ((p.1 ∪ p.2).card,decide (noSpecial (p.1 ∪ p.2)))

def pairStratum (P : Finset (Finset GridPoint × Finset GridPoint)) (k : ℕ) (regular : Bool) :=
  P.filter (fun p => pairTag p = (k,regular))

/-- The explicit finite second-moment bound, with all overlap and exceptional
classes still visible as geometric cardinalities. -/
def strataBudget {c n} (E : Construction c n) (both : Bool)
    (P : Finset (Finset GridPoint × Finset GridPoint)) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1),
    ((pairStratum P j true).card * patternBudget E both j true +
      (pairStratum P j false).card * patternBudget E both j false)

theorem pair_sum_budget {c n} (E : Construction c n) (law : PatternLaw E)
    (w : MomentPaperWindow E) (both : Bool)
    (P : Finset (Finset GridPoint × Finset GridPoint)) (k : ℕ)
    (small : k ≤ 80) (rank : k ≤ R n)
    (size : ∀p∈P,(p.1 ∪ p.2).card ≤ k) :
    (∑ p ∈ P, (inclusion E both (p.1 ∪ p.2):ℝ)) ≤ strataBudget E both P k := by
  have bound := Finset.sum_le_sum (s:=P) (fun p hp =>
    inclusion_budget E law w both (p.1 ∪ p.2) ((size p hp).trans small) ((size p hp).trans rank))
  have maps : ∀p∈P,pairTag p ∈ Finset.range (k+1) ×ˢ (Finset.univ : Finset Bool) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := size p hp;dsimp only [pairTag];omega),Finset.mem_univ _⟩
  have grouped := Finset.sum_fiberwise_of_maps_to' maps
    (fun tag : ℕ × Bool => patternBudget E both tag.1 tag.2)
  apply bound.trans_eq
  change (∑p∈P,patternBudget E both (pairTag p).1 (pairTag p).2) = _
  rw [←grouped,Finset.sum_product]
  unfold strataBudget pairStratum
  apply Finset.sum_congr rfl
  intro j _
  simp [add_comm]

theorem count_second_moment_budget {c n} (E : Construction c n) (law : PatternLaw E)
    (w : MomentPaperWindow E) (both : Bool) (Q : Finset (Finset GridPoint))
    (rank : 8 ≤ R n) (four : ∀V∈Q,V.card=4) :
    (E.population.average (fun o => (count both Q o)^2):ℝ) ≤
      strataBudget E both (Q ×ˢ Q) 8 := by
  rw [expected_count_square]
  push_cast
  have bound := pair_sum_budget E law w both (Q ×ˢ Q) 8 (by decide) rank (by
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact (Finset.card_union_le _ _).trans_eq (by rw [four _ ha,four _ hb]))
  simpa only [Finset.sum_product] using bound

theorem overlap_first_moment_budget {c n} (E : Construction c n) (law : PatternLaw E)
    (w : MomentPaperWindow E) (both : Bool) (Q : Finset (Finset GridPoint))
    (rank : 8 ≤ R n) (four : ∀V∈Q,V.card=4) :
    (E.population.average (overlapCount both Q):ℝ) ≤
      strataBudget E both (overlaps Q) 8 := by
  rw [expected_overlapCount,Rat.cast_sum]
  apply pair_sum_budget E law w both _ 8 (by decide) rank
  intro p hp
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  exact (Finset.card_union_le _ _).trans_eq (by rw [four _ ha,four _ hb])

/-- The sharp first-moment center before taking the geometric asymptotic. -/
def meanCenter {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) (k : ℕ) : ℚ :=
  Q.card * (if both then E.α+E.β else E.α)^k / (n:ℚ)^k

def meanError {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) (k : ℕ) : ℝ :=
  Q.card * (if both then (2:ℝ)^k else 1) *
    ThirdLayer.PopulationTransfer.envelope n E.H k / (n:ℝ)^k

theorem count_mean_error {c n} (E : Construction c n) (law : PatternLaw E)
    (both : Bool) (Q : Finset (Finset GridPoint)) (k : ℕ) (rank : k ≤ R n)
    (size : ∀V∈Q,V.card=k)
    (good : ∀V∈Q,JointPattern.Grid.compatible n (SecondGeometry.directions (R n)) V) :
    ((|E.population.average (count both Q)-meanCenter E both Q k|:ℚ):ℝ) ≤
      meanError E both Q k := by
  have scaled := fresh_count_error E law both Q k rank size good
  have np : (0:ℚ)<n := by exact_mod_cast E.positive
  have nr : (0:ℝ)<n := by exact_mod_cast E.positive
  have id : (n:ℚ)^k * (E.population.average (count both Q)-meanCenter E both Q k) =
      (n:ℚ)^k*E.population.average (count both Q) - Q.card*(if both then E.α+E.β else E.α)^k := by
    unfold meanCenter
    field_simp
  rw [←id,abs_mul,abs_of_nonneg (pow_nonneg np.le _),Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] at scaled
  exact (le_div_iff₀ (pow_pos nr _)).mpr (by simpa only [mul_comm] using scaled)

/-- A fully quantitative Chebyshev bound on the actual sampler. The only
remaining input to an asymptotic proof is geometric control of the explicitly
defined finite pair strata; no abstract variance law is assumed. -/
theorem count_probability_budget {c n} (E : Construction c n) (law : PatternLaw E)
    (w : MomentPaperWindow E) (both : Bool) (Q : Finset (Finset GridPoint))
    (rank : 8 ≤ R n) (four : ∀V∈Q,V.card=4)
    (good : ∀V∈Q,JointPattern.Grid.compatible n (SecondGeometry.directions (R n)) V)
    (t : ℚ) (positive : 0<t) :
    (probability E (fun o => t ≤ |count both Q o-meanCenter E both Q 4|):ℝ) ≤
      (strataBudget E both (Q ×ˢ Q) 8 - (meanCenter E both Q 4:ℝ)^2 +
        2*(meanCenter E both Q 4:ℝ)*meanError E both Q 4)/(t:ℝ)^2 := by
  let m := meanCenter E both Q 4
  have m0 : (0:ℝ)≤(m:ℝ) := by
    dsimp [m,meanCenter]
    push_cast
    positivity
  have error := count_mean_error E law both Q 4 (by omega) four good
  change ((|E.population.average (count both Q)-m|:ℚ):ℝ) ≤ meanError E both Q 4 at error
  rw [Rat.cast_abs,Rat.cast_sub] at error
  have second := count_second_moment_budget E law w both Q rank four
  have identity := centered_second_moment E both Q m
  rw [←expected_count_square,←expected_count] at identity
  have identityReal := congrArg (fun x : ℚ => (x:ℝ)) identity
  push_cast at identityReal
  have pay : (E.population.average (fun o => (count both Q o-m)^2):ℝ) ≤
      strataBudget E both (Q ×ˢ Q) 8 - (m:ℝ)^2 + 2*(m:ℝ)*meanError E both Q 4 := by
    rw [identityReal]
    have lower := (abs_le.mp error).1
    nlinarith only [second,lower,mul_nonneg m0 (by linarith only [lower] :
      0 ≤ (E.population.average (count both Q):ℝ)-(m:ℝ)+meanError E both Q 4)]
  have cheb := count_deviation E both Q m t positive
  rw [←centered_second_moment] at cheb
  have chebReal : (probability E (fun o => t≤|count both Q o-m|):ℝ) ≤
      (E.population.average (fun o => (count both Q o-m)^2):ℝ)/(t:ℝ)^2 := by exact_mod_cast cheb
  exact chebReal.trans (div_le_div_of_nonneg_right pay (sq_nonneg _))

end
end NoFourCircle.DeletionConcentration
