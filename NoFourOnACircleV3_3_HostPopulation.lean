import NoFourOnACircleV3_3_HostSecondSampler
import NoFourOnACircleV3_2_TwoLayerTheorem

/-! # One physical two-layer experiment for each host

The first layer is the proved first matching restricted to the host.  The
second layer uses the actual host sampler.  This module constructs the joint
finite probability space and proves its support and conditional spread; it
does not assume or assert the still-to-be-proved host finite-pattern estimate.
-/
namespace NoFourCircle.HostPopulation
open FirstLineGraph FirstSource FirstDirections SecondGraph TwoColourPopulation
open RootTestVariance RootTestGeometry RowConditional PaperScale BandwidthImplementation
open JointPattern.Grid
noncomputable section

/-- Draw both layers on one finite space, preserving the full old history. -/
def joint {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint)
    (L : FiniteLaw GridPoint) (H σ : ℚ) (hp : 2 < H)
    (lo : (n:ℝ)^(98/100:ℝ) ≤ (D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ) ≤ 2*n) :
    Population (List GridPoint × List GridPoint) :=
  bind (fromPrior L) (fun o => push
    (HostSecondSampler.layer win hn host (oldSites n o) H σ hp lo hi)
    (fun ys => (o, ys.map label)))

private theorem labeled_event {n : ℕ} (Q ys : List (Site n)) :
    occurs (Q.map label) (ys.map label) = occurs Q ys := by
  unfold occurs
  congr 1
  apply propext
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h a ha
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp (h _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
    exact label_inj eq ▸ hb
  · intro h x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨a, h a ha, rfl⟩

/-- All first/second-layer query probabilities are averages under this
same joint experiment, rather than separately chosen pattern laws. -/
theorem joint_event {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint)
    (L : FiniteLaw GridPoint) (H σ : ℚ) (hp : 2 < H)
    (lo : (n:ℝ)^(98/100:ℝ) ≤ (D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ) ≤ 2*n)
    (I : List GridPoint) (Q : List (Site n)) :
    (joint win hn host L H σ hp lo hi).average
      (fun o => occurs I o.1 * occurs (Q.map label) o.2) =
    mean L (fun o => occurs I o * HostSecondSampler.actualProb win hn host (oldSites n o) H σ hp lo hi Q) := by
  simp only [joint, bind_average, push_average, labeled_event, average_scale,
    HostSecondSampler.layer_event, prior_average]

/-- Host inclusion and all heavy resource constraints hold at every atom,
including atoms of zero mass. -/
theorem joint_support {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint)
    (L : FiniteLaw GridPoint) (H σ : ℚ) (hp : 2 < H)
    (lo : (n:ℝ)^(98/100:ℝ) ≤ (D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ) ≤ 2*n)
    (support : ∀ o ∈ L.outcomes, o.Nodup ∧ gridOK n (dirs (R n)) o = true ∧ ∀ p ∈ o, p ∈ host) :
    let P := joint win hn host L H σ hp lo hi
    ∀ k, PaperCompatible n (R n) (P.outcome k).1.toFinset (P.outcome k).2.toFinset ∧
      (P.outcome k).1.Nodup ∧ (P.outcome k).2.Nodup ∧
      (∀ p ∈ (P.outcome k).1, p ∈ host) ∧ (∀ p ∈ (P.outcome k).2, p ∈ host) := by
  intro P k
  let o := L.outcomes.get k.1
  let M := oldSites n o
  let ys := (HostSecondSampler.layer win hn host M H σ hp lo hi).outcome k.2
  have supp := support o (List.get_mem _ _)
  have good := (PaperPattern.as_ok n (dirs (R n)) o).mpr supp.2.1
  have image := old_sites_image o (fun x h => List.mem_toFinset.mp (good.1 (List.mem_toFinset.mpr h)))
  have matched :=  HostSecondSampler.layer_matches win hn host M H σ hp lo hi k.2
  have allowed := HostSecondSampler.layer_support win hn host M H σ hp lo hi k.2
  refine ⟨atom_compatible M o image good ys matched (fun p hp => (allowed p hp).1),
    supp.1, matched.1.map (fun _ _ eq => label_inj eq), supp.2.2, ?_⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (allowed q hq).2

/-- Concrete host data sufficient to run the two-layer experiment.  No
finite-pattern or moment estimates are fields of this construction. -/
structure Construction (c : ℝ) (n : ℕ) (host : Finset GridPoint) where
  window : Window n
  positive : 1 ≤ n
  prior : FiniteLaw GridPoint
  μ : ℚ
  H : ℚ
  σ : ℚ
  width : 2 < H
  bandwidth : (R n:ℝ) ≤ (H:ℝ) ∧ (H:ℝ) ≤ realWidth c n
  floors : ∀ k ≤ n, CyclicProjection.halfBand k H = ⌊(k:ℝ)/realWidth c n⌋₊
  slack : (n:ℝ)^(-(1/20):ℝ) ≤ (σ:ℝ) ∧ (σ:ℝ) ≤ 2*(n:ℝ)^(-(1/20):ℝ) ∧ σ ≤ 1
  minDegree : (n:ℝ)^(98/100:ℝ) ≤ (D₂ n H σ:ℝ)
  maxDegree : (D₂ n H σ:ℝ) ≤ 2*n
  firstLaw : SourceLaw prior (HostSource.hostOK host (gridOK n (dirs (R n)))) μ (εn n) ((B n)^10001)
  support : ∀ o ∈ prior.outcomes, o.Nodup ∧ gridOK n (dirs (R n)) o = true ∧ ∀ p ∈ o, p ∈ host

def Construction.population {c n host} (E : Construction c n host) :
    Population (List GridPoint × List GridPoint) :=
  joint E.window E.positive host E.prior E.H E.σ E.width E.minDegree E.maxDegree

def Construction.α {c n host} (E : Construction c n host) : ℚ := (n:ℚ)*E.μ
def Construction.β {c n host} (E : Construction c n host) : ℚ :=
  (n:ℚ)*secondScale n E.H E.σ/W E.H

/-- A uniform actual two-layer construction exists for every host.  The
near-unit scalars are the matching intensities; a second-layer expected-size
claim still requires the host finite-pattern estimate. -/
theorem host_two_layer_construction {c : ℝ} (cp : 0 < c) : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ host : Finset GridPoint, ∃ E : Construction c n host,
      (1 - 12*(n:ℝ)^(-(1/100000):ℝ) ≤ (E.α:ℝ) ∧ (E.α:ℝ) ≤ 1 - 2*(n:ℝ)^(-(1/100000):ℝ)) ∧
      (1 - 16*(n:ℝ)^(-(1/100000):ℝ) ≤ (E.β:ℝ) ∧ (E.β:ℝ) ≤ 1 - 2*(n:ℝ)^(-(1/100000):ℝ)) ∧
      (∀ k, PaperCompatible n (R n) (E.population.outcome k).1.toFinset (E.population.outcome k).2.toFinset ∧
        (∀ p ∈ (E.population.outcome k).1, p ∈ host) ∧ (∀ p ∈ (E.population.outcome k).2, p ∈ host)) := by
  filter_upwards [choices cp, HostSource.first_host_source, eventually_window,
    Filter.eventually_ge_atTop (1:ℕ)] with n params first w hn
  intro host
  obtain ⟨H, σ, hp, rh, hx, bands, sl, su, s1, dl, du⟩ := params
  obtain ⟨L, source, support, al, au⟩ := first host
  let μ := paperIntensity n (NibbleSchedule.canonicalSlots (firstGraph n (R n)) (fun _ => 1)) (theta (R n)) n
  let E : Construction c n host := ⟨w, hn, L, μ, H, σ, hp, ⟨rh, hx⟩,
    bands, ⟨sl, su, s1⟩, dl, du, source, support⟩
  have npos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have s0 : 0 ≤ σ := by exact_mod_cast (Real.rpow_nonneg npos.le (-(1/20):ℝ)).trans sl
  have aeq : (E.α:ℝ) = (n:ℝ)*(μ:ℝ) := by simp only [E, Construction.α, Rat.cast_mul, Rat.cast_natCast]
  have beq : (E.β:ℝ) = (n:ℝ)*(secondScale n H σ:ℝ)/(W H:ℝ) := by
    simp only [E, Construction.β, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
  refine ⟨E, ⟨aeq ▸ al, aeq ▸ au⟩, ?_, ?_⟩
  · exact ⟨beq ▸ beta_lower w hn H σ hp s0 su dl du,
      beq ▸ (beta_upper w hn H σ hp s0 dl du).2.2⟩
  · intro k
    have h := joint_support w hn host L H σ hp dl du support k
    exact ⟨h.1, h.2.2.2⟩

end
end NoFourCircle.HostPopulation
