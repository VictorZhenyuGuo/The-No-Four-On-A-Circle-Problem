import NoFourOnACircleV3_3_ConcentrationOverlap
import NoFourOnACircleV3_3_DeletionGeometry

/-! # Section 7 for the actual sampler

The concentration statements quantify uniformly over the actual constructions.
In particular, a single previously chosen sequence of populations satisfies
these conclusions; the probability law is not chosen afresh for each tolerance.
-/
namespace NoFourCircle.DeletionConcentration
open Filter TwoColourPopulation PaperScale ThirdLayer.SquareReference ThirdLayer.PopulationTransfer
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

def limitValue (both : Bool) : ℝ := (if both then 16 else 1)*collinearConstant

def normalizedLightCount (n : ℕ) (both : Bool) (o : List GridPoint × List GridPoint) : ℝ :=
  (R n:ℝ)/(n:ℝ)*(count both (lightFamily n (R n)) o:ℝ)

def normalizedOverlap (n : ℕ) (both : Bool) (o : List GridPoint × List GridPoint) : ℝ :=
  (R n:ℝ)/(n:ℝ)*(overlapCount both (lightFamily n (R n)) o:ℝ)

def normalizedDeletion (n : ℕ) (both : Bool) (o : List GridPoint × List GridPoint) : ℝ :=
  (R n:ℝ)/(n:ℝ)*(PackingLaw.deletionNumber (selected both o).toList:ℝ)

theorem normalized_center_error {c n} (E : Construction c n) (near : NearUnit E)
    (w : MomentPaperWindow E) (both : Bool) :
    |(R n:ℝ)/(n:ℝ)*(meanCenter E both (lightFamily n (R n)) 4:ℝ)-limitValue both| ≤
      meanLimitError n := by
  let D := geometricMass n
  let g : ℝ := (((if both then E.α+E.β else E.α):ℚ):ℝ)^4
  let b : ℝ := if both then 16 else 1
  have D0 : 0≤D := geometricMass_nonneg n
  have b0 : 0≤b := by cases both <;> norm_num [b]
  have b16 : b≤16 := by cases both <;> norm_num [b]
  have first : |D*g-D*b|≤D*(896*(n:ℝ)^(-(1/100000):ℝ)) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg D0]
    exact mul_le_mul_of_nonneg_left (near_fourth_power E near w both) D0
  have second : |D*b-b*collinearConstant|≤16*|D-collinearConstant| := by
    rw [mul_comm b collinearConstant,←sub_mul,abs_mul,abs_of_nonneg b0]
    exact (mul_le_mul_of_nonneg_left b16 (abs_nonneg _)).trans_eq (mul_comm ..)
  rw [normalized_center]
  change |D*g-b*collinearConstant|≤_
  apply (abs_sub_le _ (D*b) _).trans ((add_le_add first second).trans ?_)
  unfold meanLimitError
  have extra : 0≤D*(16*(n:ℝ)^(-(399/1000):ℝ)) := by positivity
  dsimp only [D] at *
  linarith only [extra]

/-- Uniform convergence in probability of the actual light-collinear counts,
with the literal constants 7/(10π²) and 16·7/(10π²). -/
theorem eventually_count_concentration {c : ℝ} (cp : 0<c)
    (ε η : ℝ) (ep : 0<ε) (hp : 0<η) : ∀ᶠ n : ℕ in atTop,
    ∀E : Construction c n,NearUnit E → PatternLaw E → MomentPaperWindow E → ∀both : Bool,
      (probability E (fun o => ε≤|normalizedLightCount n both o-limitValue both|):ℝ)<η := by
  have centerSmall : ∀ᶠ n : ℕ in atTop,meanLimitError n<ε/2 :=
    meanLimitError_tendsto.eventually (gt_mem_nhds (by positivity))
  have decay : Tendsto (fun n => 4*varianceLimitError n/ε^2) atTop (𝓝 0) := by
    simpa using (varianceLimitError_tendsto.const_mul 4).div_const (ε^2)
  have tail : ∀ᶠ n : ℕ in atTop,4*varianceLimitError n/ε^2<η := decay.eventually (gt_mem_nhds hp)
  filter_upwards [eventually_actual_variance cp,centerSmall,tail] with n var center tail
  intro E near law w both
  have close := (normalized_center_error E near w both).trans center.le
  have prob := shifted_count_chebyshev E both (lightFamily n (R n))
    (meanCenter E both (lightFamily n (R n)) 4) ((R n:ℝ)/(n:ℝ)) (limitValue both) ε ep close
  have scale := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (var E law w both)
    (by norm_num : (0:ℝ)≤4)) (sq_nonneg ε)
  have bound : (probability E (fun o => ε≤|normalizedLightCount n both o-limitValue both|):ℝ)≤
      4*varianceLimitError n/ε^2 := by
    exact prob.trans (by simpa only [mul_assoc] using scale)
  exact bound.trans_lt tail

/-- The number of overlapping pairs is negligible on the same actual law. -/
theorem eventually_overlap_negligible {c : ℝ} (cp : 0<c)
    (ε η : ℝ) (ep : 0<ε) (hp : 0<η) : ∀ᶠ n : ℕ in atTop,
    ∀E : Construction c n,PatternLaw E → MomentPaperWindow E → ∀both : Bool,
      (probability E (fun o => ε≤normalizedOverlap n both o):ℝ)<η := by
  have decay : Tendsto (fun n => overlapLimitError n/ε) atTop (𝓝 0) := by
    simpa using overlapLimitError_tendsto.div_const ε
  have tail : ∀ᶠ n : ℕ in atTop,overlapLimitError n/ε<η := decay.eventually (gt_mem_nhds hp)
  filter_upwards [eventually_actual_overlap cp,tail] with n ov tail
  intro E law w both
  have prob := scaled_overlap_markov E both (lightFamily n (R n)) ((R n:ℝ)/(n:ℝ)) ε
    (by positivity) ep
  exact (prob.trans (div_le_div_of_nonneg_right (ov E law w both) ep.le)).trans_lt tail

private theorem deletion_deviation {c n} (E : Construction c n) (both : Bool) (i : E.population.Ω) :
    |normalizedDeletion n both (E.population.outcome i)-limitValue both| ≤
      |normalizedLightCount n both (E.population.outcome i)-limitValue both|+
        normalizedOverlap n both (E.population.outcome i) := by
  have sandwich := ActualDeletion.actual_deletion_sandwich E both i
  have lo : (count both (lightFamily n (R n)) (E.population.outcome i):ℝ)-
      (overlapCount both (lightFamily n (R n)) (E.population.outcome i):ℝ) ≤
        (PackingLaw.deletionNumber (selected both (E.population.outcome i)).toList:ℝ) := by
    exact_mod_cast sandwich.1
  have hi : (PackingLaw.deletionNumber (selected both (E.population.outcome i)).toList:ℝ) ≤
      (count both (lightFamily n (R n)) (E.population.outcome i):ℝ) := by exact_mod_cast sandwich.2
  have s0 : (0:ℝ)≤(R n:ℝ)/(n:ℝ) := by positivity
  have lower := mul_le_mul_of_nonneg_left lo s0
  have upper := mul_le_mul_of_nonneg_left hi s0
  have Y0 : (0:ℚ)≤overlapCount both (lightFamily n (R n)) (E.population.outcome i) :=
    Finset.sum_nonneg (fun _ _ => by unfold indicator;split <;> norm_num)
  have Yr : (0:ℝ)≤(overlapCount both (lightFamily n (R n)) (E.population.outcome i):ℝ) := by exact_mod_cast Y0
  have overlap0 : 0≤normalizedOverlap n both (E.population.outcome i) := mul_nonneg s0 Yr
  have ab := abs_le.mp (le_refl |normalizedLightCount n both (E.population.outcome i)-limitValue both|)
  rw [abs_le]
  dsimp only [normalizedDeletion,normalizedLightCount,normalizedOverlap] at *
  constructor <;> linarith only [lower,upper,overlap0,ab.1,ab.2]

/-- The actual minimum deletion numbers, uniformly over any previously chosen
sequence of the constructed populations. All geometric and probabilistic
hypotheses needed for the sandwich have been proved and discharged. -/
theorem eventually_deletion_concentration {c : ℝ} (cp : 0<c)
    (ε η : ℝ) (ep : 0<ε) (hp : 0<η) : ∀ᶠ n : ℕ in atTop,
    ∀E : Construction c n,NearUnit E → PatternLaw E → MomentPaperWindow E → ∀both : Bool,
      (probability E (fun o => ε≤|normalizedDeletion n both o-limitValue both|):ℝ)<η := by
  filter_upwards [eventually_count_concentration cp (ε/2) (η/2) (by positivity) (by positivity),
    eventually_overlap_negligible cp (ε/2) (η/2) (by positivity) (by positivity)] with n counts overlaps
  intro E near law w both
  let A := fun o => ε≤|normalizedDeletion n both o-limitValue both|
  let B := fun o => ε/2≤|normalizedLightCount n both o-limitValue both|
  let C := fun o => ε/2≤normalizedOverlap n both o
  have inc (i) (bad : A (E.population.outcome i)) :
      B (E.population.outcome i) ∨ C (E.population.outcome i) := by
    by_cases h : B (E.population.outcome i)
    · exact Or.inl h
    · right
      by_contra no
      have bsmall := lt_of_not_ge h
      have csmall := lt_of_not_ge no
      have dev := deletion_deviation E both i
      dsimp only [A,B,C] at *
      linarith only [bad,bsmall,csmall,dev]
  have mono : (probability E A:ℝ)≤(probability E B:ℝ)+(probability E C:ℝ) := by
    exact_mod_cast (probability_atom_mono E A (fun o => B o ∨ C o) inc).trans (probability_or_le E B C)
  have countBound := counts E near law w both
  have overlapBound := overlaps E law w both
  change (probability E A:ℝ)<η
  change (probability E B:ℝ)<η/2 at countBound
  change (probability E C:ℝ)<η/2 at overlapBound
  linarith only [mono,countBound,overlapBound]

/-- Both deletion conclusions hold simultaneously with probability tending to
one on the same population. -/
theorem eventually_simultaneous_deletion {c : ℝ} (cp : 0<c)
    (ε η : ℝ) (ep : 0<ε) (hp : 0<η) : ∀ᶠ n : ℕ in atTop,
    ∀E : Construction c n,NearUnit E → PatternLaw E → MomentPaperWindow E →
      (probability E (fun o =>
        ε≤|normalizedDeletion n false o-collinearConstant| ∨
        ε≤|normalizedDeletion n true o-16*collinearConstant|):ℝ)<η := by
  filter_upwards [eventually_deletion_concentration cp ε (η/2) ep (by positivity)] with n bound
  intro E near law w
  have a := bound E near law w false
  have b := bound E near law w true
  simp only [limitValue,Bool.false_eq_true,if_false,if_true,one_mul] at a b
  have union := probability_or_le E
    (fun o => ε≤|normalizedDeletion n false o-collinearConstant|)
    (fun o => ε≤|normalizedDeletion n true o-16*collinearConstant|)
  have realUnion := (Rat.cast_le (K:=ℝ)).mpr union
  rw [Rat.cast_add] at realUnion
  linarith only [a,b,realUnion]

/-- Unconditional Section 7 realization: the input is an actual construction,
not an abstract law satisfying assumed `CountLimits`. -/
theorem actual_section_seven : ∃c : ℝ,0<c ∧ ∀ε η : ℝ,0<ε → 0<η → ∀ᶠ n : ℕ in atTop,
    ∃E : Construction c n,NearUnit E ∧ PatternLaw E ∧ MomentPaperWindow E ∧
      (probability E (fun o =>
        ε≤|normalizedDeletion n false o-collinearConstant| ∨
        ε≤|normalizedDeletion n true o-16*collinearConstant|):ℝ)<η := by
  obtain ⟨c,cp,actual⟩ := paper_moment_window_near_unit
  refine ⟨c,cp,?_⟩
  intro ε η ep hp
  filter_upwards [actual,eventually_simultaneous_deletion cp ε η ep hp] with n data bound
  obtain ⟨E,near,w,law,_⟩ := data
  exact ⟨E,near,law,w,bound E near law w⟩

end
end NoFourCircle.DeletionConcentration
