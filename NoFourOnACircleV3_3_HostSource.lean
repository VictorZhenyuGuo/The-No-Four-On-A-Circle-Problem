import NoFourOnACircleV3_2_FirstSource

/-! # An actual first-layer law on every host

Intersect the already constructed first matching with the allowed sites.  The
pushforward coalesces identical outputs and removes repetitions.  Inclusion
probabilities on the host are unchanged; queries outside the host have zero
probability.  The construction works simultaneously for every host with the
same parameter threshold and intensity.
-/
namespace NoFourCircle.HostSource
open RootTestVariance SourceMatching FirstSource FirstDirections RowConditional
open scoped BigOperators
noncomputable section

section Restriction
variable {α : Type} [DecidableEq α]

def restrictOutcome (host : Finset α) (o : List α) : List α :=
  (o.toFinset ∩ host).toList

@[simp] theorem mem_restrictOutcome (host : Finset α) (o : List α) (p : α) :
    p ∈ restrictOutcome host o ↔ p ∈ o ∧ p ∈ host := by
  simp [restrictOutcome]

omit [DecidableEq α] in
private theorem atom_mass (L : FiniteLaw α) :
    (∑ i : Fin L.outcomes.length, L.mass (L.outcomes.get i)) = 1 :=
  (sum_positions L.outcomes L.mass).trans L.normalized

def restrictLaw (host : Finset α) (L : FiniteLaw α) : FiniteLaw α :=
  imageLaw (fun i : Fin L.outcomes.length => restrictOutcome host (L.outcomes.get i))
    (fun i => L.mass (L.outcomes.get i))
    (fun i => L.nonnegative _ (List.get_mem _ i)) (atom_mass L)

theorem mean_restrict (host : Finset α) (L : FiniteLaw α) (f : List α → ℚ) :
    mean (restrictLaw host L) f = mean L (fun o => f (restrictOutcome host o)) := by
  unfold restrictLaw
  rw [image_mean]
  exact sum_positions L.outcomes (fun o => L.mass o * f (restrictOutcome host o))

theorem restrict_support {host : Finset α} {L : FiniteLaw α} {o : List α}
    (ho : o ∈ (restrictLaw host L).outcomes) :
    ∃ old ∈ L.outcomes, o = restrictOutcome host old := by
  obtain ⟨i, hi⟩ := image_support _ _ _ _ _ ho
  exact ⟨L.outcomes.get i, List.get_mem _ i, hi.symm⟩

theorem support_nodup {host : Finset α} {L : FiniteLaw α} {o : List α}
    (ho : o ∈ (restrictLaw host L).outcomes) : o.Nodup := by
  obtain ⟨old, _, rfl⟩ := restrict_support ho
  exact Finset.nodup_toList _

theorem support_in_host {host : Finset α} {L : FiniteLaw α} {o : List α}
    (ho : o ∈ (restrictLaw host L).outcomes) : ∀ p ∈ o, p ∈ host := by
  obtain ⟨old, _, rfl⟩ := restrict_support ho
  intro p hp
  exact (mem_restrictOutcome host old p).mp hp |>.2

theorem occurs_restrict_of_subset (host : Finset α) (S o : List α)
    (inside : ∀ p ∈ S, p ∈ host) :
    occurs S (restrictOutcome host o) = occurs S o := by
  have same : S.all (fun p => decide (p ∈ restrictOutcome host o)) = true ↔
      S.all (fun p => decide (p ∈ o)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq, mem_restrictOutcome]
    exact ⟨fun h p hp => (h p hp).1, fun h p hp => ⟨h p hp, inside p hp⟩⟩
  unfold occurs
  rw [if_congr same rfl rfl]

theorem occurs_restrict_of_not_subset (host : Finset α) (S o : List α)
    (outside : ¬∀ p ∈ S, p ∈ host) : occurs S (restrictOutcome host o) = 0 := by
  apply if_neg
  intro yes
  apply outside
  intro p hp
  exact ((mem_restrictOutcome host o p).mp
    (of_decide_eq_true (List.all_eq_true.mp yes p hp))).2

theorem inclusion_restrict_of_subset (host : Finset α) (L : FiniteLaw α) (S : List α)
    (inside : ∀ p ∈ S, p ∈ host) :
    inclusion (restrictLaw host L) S = inclusion L S := by
  unfold inclusion
  rw [mean_restrict]
  simp_rw [occurs_restrict_of_subset host S _ inside]

theorem inclusion_restrict_of_not_subset (host : Finset α) (L : FiniteLaw α) (S : List α)
    (outside : ¬∀ p ∈ S, p ∈ host) : inclusion (restrictLaw host L) S = 0 := by
  unfold inclusion
  rw [mean_restrict]
  simp_rw [occurs_restrict_of_not_subset host S _ outside]
  simp [mean, sumF]


/-- Exact expected size of the restricted finite set, without any independence
assumption.  It is the sum of the original one-site inclusion probabilities. -/
theorem expected_size_restrict (host : Finset α) (L : FiniteLaw α) :
    mean (restrictLaw host L) (fun o => (o.length : ℚ)) =
      ∑ p ∈ host, inclusion L [p] := by
  have pointwise (o : List α) : (restrictOutcome host o).length =
      (host.filter (fun p => p ∈ o)).card := by
    have same : o.toFinset ∩ host = host.filter (fun p => p ∈ o) := by
      ext p
      simp [and_comm]
    simp only [restrictOutcome, Finset.length_toList, same]
  have rational (o : List α) : ((restrictOutcome host o).length : ℚ) =
      ∑ p ∈ host, occurs [p] o := by
    rw [pointwise, Finset.card_eq_sum_ones]
    simp [occurs]
  rw [mean_restrict]
  change (L.outcomes.map (fun o => L.mass o * ((restrictOutcome host o).length : ℚ))).sum = _
  rw [←sum_positions L.outcomes (fun o => L.mass o * ((restrictOutcome host o).length : ℚ))]
  simp_rw [rational, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  exact sum_positions L.outcomes (fun o => L.mass o * occurs [p] o)

def hostOK (host : Finset α) (ok : List α → Bool) (S : List α) : Bool :=
  ok S && S.all (fun p => decide (p ∈ host))

/-- Restriction preserves the actual finite-pattern law, with no new
probabilistic input and the same intensity, error and cutoff. -/
theorem source_restrict (host : Finset α) (L : FiniteLaw α) (ok : List α → Bool)
    (μ ε : ℚ) (cut : ℕ) (source : SourceLaw L ok μ ε cut) :
    SourceLaw (restrictLaw host L) (hostOK host ok) μ ε cut := by
  intro S nd small
  by_cases inside : ∀ p ∈ S, p ∈ host
  · have yes : S.all (fun p => decide (p ∈ host)) = true := by simpa using inside
    simpa only [hostOK, yes, Bool.and_true,
      inclusion_restrict_of_subset host L S inside] using source S nd small
  · have no : S.all (fun p => decide (p ∈ host)) = false := by
      exact Bool.eq_false_iff.mpr (by simpa using inside)
    simp only [hostOK, no, Bool.and_false, Bool.false_eq_true, if_false]
    exact inclusion_restrict_of_not_subset host L S inside

/-- The first-layer expected number of selected allowed sites follows from
the one-point source law, uniformly in the geometry of the host. -/
theorem expected_size_bounds (host : Finset α) (L : FiniteLaw α) (ok : List α → Bool)
    (μ ε : ℚ) (cut : ℕ) (source : SourceLaw L ok μ ε cut) (one : 1 ≤ cut)
    (single : ∀ p ∈ host, ok [p] = true) :
    (1 - ε) * μ * (host.card : ℚ) ≤ mean (restrictLaw host L) (fun o => (o.length : ℚ)) ∧
    mean (restrictLaw host L) (fun o => (o.length : ℚ)) ≤ (1 + ε) * μ * (host.card : ℚ) := by
  have at_point (p : α) (hp : p ∈ host) :
      (1 - ε) * μ ≤ inclusion L [p] ∧ inclusion L [p] ≤ (1 + ε) * μ := by
    have h := source [p] (by simp) (by simpa using one)
    simpa only [single p hp, if_true, Envelope, reference, List.length_singleton, pow_one] using h
  rw [expected_size_restrict]
  constructor
  · have h := Finset.sum_le_sum (fun p hp => (at_point p hp).1)
    have c : (∑ p ∈ host, (1 - ε) * μ) = (1 - ε) * μ * (host.card : ℚ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    rwa [c] at h
  · have h := Finset.sum_le_sum (fun p hp => (at_point p hp).2)
    have c : (∑ p ∈ host, (1 + ε) * μ) = (1 + ε) * μ * (host.card : ℚ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    rwa [c] at h

end Restriction

theorem gridOK_mono {n : ℕ} {ds S T : List GridPoint}
    (good : gridOK n ds T = true) (sub : ∀ p ∈ S, p ∈ T) :
    gridOK n ds S = true := by
  simp only [gridOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at good ⊢
  exact ⟨fun p hp => good.1 p (sub p hp),
    fun p hp q hq => good.2 p (sub p hp) q (sub q hq)⟩

/-- The actual first matching on every allowed host, with a threshold
independent of that host.  The intensity is exactly the original first-layer
intensity.  Every outcome is a finite set of allowed sites. -/
theorem first_host_source : ∀ᶠ n : ℕ in Filter.atTop,
    let r := PaperScale.R n
    let G := firstGraph n r
    let μ := PaperScale.paperIntensity n (NibbleSchedule.canonicalSlots G (fun _ => 1)) (theta r) n
    let ε := NibbleScale.scale (PaperScale.B n) (-51000)
    ∀ host : Finset GridPoint, ∃ L : FiniteLaw GridPoint,
      SourceLaw L (hostOK host (gridOK n (dirs r))) μ ε ((PaperScale.B n)^10001) ∧
      (∀ o ∈ L.outcomes, o.Nodup ∧ gridOK n (dirs r) o = true ∧ ∀ p ∈ o, p ∈ host) ∧
      1 - 12*(n:ℝ)^(-(1/100000):ℝ) ≤ n*(μ:ℝ) ∧
      n*(μ:ℝ) ≤ 1 - 2*(n:ℝ)^(-(1/100000):ℝ) := by
  filter_upwards [first_source] with n data
  obtain ⟨L, source, support, lower, upper⟩ := data
  dsimp only
  intro host
  refine ⟨restrictLaw host L, source_restrict host L _ _ _ _ source, ?_, lower, upper⟩
  intro o ho
  refine ⟨support_nodup ho, ?_, support_in_host ho⟩
  obtain ⟨old, hold, rfl⟩ := restrict_support ho
  exact gridOK_mono (support old hold) (fun p hp => (mem_restrictOutcome host old p).mp hp |>.1)

end
end NoFourCircle.HostSource
