import NoFourOnACircleV3_3_SectionSeven

/-! # Section 7 with a single sequence fixed before every tolerance

The earlier uniform concentration theorem already applies to any selected
sequence. This interface makes that quantifier order explicit, and writes
both conclusions as genuine real limits of failure probabilities.
-/
namespace NoFourCircle.SectionSeven
open Filter TwoColourPopulation PaperScale DeletionConcentration ActualDeletion
open ThirdGraph ThirdLayer.ThirdSpread ThirdLayer.SquareReference
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 900000

/-- One actual three-layer sample, with its proved source properties. -/
structure Sample (c : ℝ) (n : ℕ) where
  construction : Construction c n
  window : MomentPaperWindow construction
  degrees : (n:ℝ)^(98/100:ℝ) ≤ (D₃ n (weightBound construction.H) construction.σ:ℝ) ∧
    (D₃ n (weightBound construction.H) construction.σ:ℝ) ≤ 2*n
  near : NearUnit construction
  pattern : PatternLaw construction
  comparison : ThirdLayer.MergedRootLines.physicalComparison construction
  loads : LoadCaps construction (2/n)
  spread : ConditionalSpread construction (actualLast construction window degrees)
  mean_size : (n:ℚ)*(5/2-12800/(R n:ℚ)) ≤
    (actualUnion construction window degrees).average (fun Y => (Y.card:ℚ))

/-- An entire family is chosen once, before epsilon or any probability target. -/
structure SampleSequence where
  c : ℝ
  positive : 0 < c
  start : ℕ
  sample : ∀ n : ℕ, start ≤ n → Sample c n

def SampleSequence.deletionFailure (s : SampleSequence) (ε : ℝ) (n : ℕ) : ℝ :=
  if hn : s.start ≤ n then
    (probability (s.sample n hn).construction (fun o =>
      ε ≤ |normalizedDeletion n false o-7/(10*Real.pi^2)| ∨
      ε ≤ |normalizedDeletion n true o-16*(7/(10*Real.pi^2))|):ℝ)
  else 0

def SampleSequence.sizeFailure (s : SampleSequence) (ε : ℝ) (n : ℕ) : ℝ :=
  if hn : s.start ≤ n then
    (((actualUnion (s.sample n hn).construction (s.sample n hn).window
      (s.sample n hn).degrees).average
        (fun Y => if ¬typicalSize n ε Y then (1:ℚ) else 0)):ℝ)
  else 0

theorem sample_sequence_exists : Nonempty SampleSequence := by
  obtain ⟨c,cp,actual⟩ := three_layer_theorem
  obtain ⟨N,tail⟩ := eventually_atTop.mp actual
  have each (n : ℕ) (hn : N ≤ n) : Nonempty (Sample c n) := by
    obtain ⟨E,w,degrees,near,law,comparison,loads,spread,size⟩ := tail n hn
    exact ⟨⟨E,w,degrees,near,law,comparison,loads,spread,size⟩⟩
  exact ⟨⟨c,cp,N,fun n hn => Classical.choice (each n hn)⟩⟩

private theorem failure_tendsto {f : ℕ → ℝ} (nonnegative : ∀ n, 0 ≤ f n)
    (bounds : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, f n < η) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (nonnegative n))
  · intro b hb
    exact bounds b hb

/-- Both minimum-deletion limits hold on this already fixed family. -/
theorem SampleSequence.deletion_tendsto (s : SampleSequence) (ε : ℝ) (ep : 0 < ε) :
    Tendsto (s.deletionFailure ε) atTop (𝓝 0) := by
  apply failure_tendsto
  · intro n
    unfold SampleSequence.deletionFailure
    split
    · exact_mod_cast probability_nonneg _ _
    · rfl
  · intro η hp
    filter_upwards [eventually_simultaneous_deletion s.positive ε η ep hp,
      eventually_ge_atTop s.start] with n bound hn
    simp only [SampleSequence.deletionFailure,dif_pos hn]
    simpa only [collinearConstant] using
      bound (s.sample n hn).construction (s.sample n hn).near (s.sample n hn).pattern
        (s.sample n hn).window

/-- The admissible-subset conclusion is on the same fixed three-layer family. -/
theorem SampleSequence.size_tendsto (s : SampleSequence) (ε : ℝ) (ep : 0 < ε) :
    Tendsto (s.sizeFailure ε) atTop (𝓝 0) := by
  apply failure_tendsto
  · intro n
    unfold SampleSequence.sizeFailure
    split
    · apply (Rat.cast_nonneg (K:=ℝ)).mpr
      unfold Population.average
      exact Finset.sum_nonneg (fun i _ => mul_nonneg
        ((actualUnion (s.sample n _).construction (s.sample n _).window
          (s.sample n _).degrees).nonneg i) (by dsimp only; split <;> norm_num))
    · rfl
  · intro η hp
    filter_upwards [eventually_typical_size s.positive ε η ep hp,
      eventually_ge_atTop s.start] with n bound hn
    simp only [SampleSequence.sizeFailure,dif_pos hn]
    exact bound (s.sample n hn).construction (s.sample n hn).near (s.sample n hn).pattern
      (s.sample n hn).window (s.sample n hn).degrees

/-- One actual sequence simultaneously realizes all Section 7 probability
limits. The existential quantifier precedes every epsilon. -/
theorem paper_deletion_fixed_sequence : ∃ s : SampleSequence, ∀ ε : ℝ, 0 < ε →
    Tendsto (s.deletionFailure ε) atTop (𝓝 0) ∧
    Tendsto (s.sizeFailure ε) atTop (𝓝 0) := by
  obtain ⟨s⟩ := sample_sequence_exists
  exact ⟨s,fun ε ep => ⟨s.deletion_tendsto ε ep,s.size_tendsto ε ep⟩⟩

end
end NoFourCircle.SectionSeven
