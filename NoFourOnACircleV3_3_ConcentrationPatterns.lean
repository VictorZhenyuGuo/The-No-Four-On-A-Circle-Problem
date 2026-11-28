import NoFourOnACircleV3_3_ConcentrationMoments
import NoFourOnACircleV3_2_OrdinaryOldSpread

/-! # Exact label expansion for the actual first-two-layer union -/
namespace NoFourCircle.DeletionConcentration
open TwoColourPopulation RootTestVariance PaperScale
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem disjoint_union_indicator (S T V : Finset GridPoint) (apart : Disjoint S T) :
    indicator (S ∪ T) V =
      ∑ I ∈ V.powerset, indicator S I * indicator T (V \ I) := by
  let J := V ∩ S
  have jmem : J ∈ V.powerset := Finset.mem_powerset.mpr Finset.inter_subset_left
  have unique (I : Finset GridPoint) (iv : I ⊆ V) (is : I ⊆ S) (it : V \ I ⊆ T) : I = J := by
    apply Finset.Subset.antisymm
    · exact fun _ hi => Finset.mem_inter.mpr ⟨iv hi,is hi⟩
    · intro x hx
      obtain ⟨xv,xs⟩ := Finset.mem_inter.mp hx
      by_contra xi
      exact (Finset.disjoint_left.mp apart) xs (it (Finset.mem_sdiff.mpr ⟨xv,xi⟩))
  rw [Finset.sum_eq_single J]
  · by_cases hit : V ⊆ S ∪ T
    · have js : J ⊆ S := Finset.inter_subset_right
      have jt : V \ J ⊆ T := by
        intro x hx
        obtain ⟨xv,xj⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp (hit xv)).resolve_left (fun xs => xj (Finset.mem_inter.mpr ⟨xv,xs⟩))
      simp [indicator,hit,js,jt]
    · have missing : ¬ V \ J ⊆ T := by
        intro sub
        apply hit
        intro x xv
        by_cases xs : x ∈ S
        · exact Finset.mem_union_left _ xs
        · exact Finset.mem_union_right _ (sub (Finset.mem_sdiff.mpr ⟨xv,fun h => xs (Finset.mem_inter.mp h).2⟩))
      simp [indicator,hit,missing]
  · intro I hi neq
    by_cases is : I ⊆ S
    · have it : ¬ V \ I ⊆ T := fun h => neq (unique I (Finset.mem_powerset.mp hi) is h)
      simp [indicator,is,it]
    · simp [indicator,is]
  · exact fun no => (no jmem).elim

private theorem occurs_toList (I : Finset GridPoint) (L : List GridPoint) :
    occurs I.toList L = indicator L.toFinset I := by
  simp [occurs,indicator,Finset.subset_iff]

/-- Because the two sampled matchings are disjoint, summing label assignments
is an equality, not merely a union bound. -/
theorem inclusion_union_by_labels {c n} (E : Construction c n) (V : Finset GridPoint) :
    inclusion E true V = ∑ I ∈ V.powerset, E.prob I.toList (V \ I).toList := by
  have split (i : E.population.Ω) :
      indicator (selected true (E.population.outcome i)) V =
        ∑ I ∈ V.powerset, occurs I.toList (E.population.outcome i).1 *
          occurs (V \ I).toList (E.population.outcome i).2 := by
    have support := joint_support E.window E.positive E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support i
    change PaperCompatible n (R n) (E.population.outcome i).1.toFinset
      (E.population.outcome i).2.toFinset at support
    simp only [occurs_toList]
    exact disjoint_union_indicator _ _ _ support.1
  unfold inclusion Construction.prob Population.average
  simp_rw [split,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem inclusion_first {c n} (E : Construction c n) (V : Finset GridPoint) :
    inclusion E false V = E.prob V.toList [] := by
  unfold inclusion Construction.prob Population.average
  apply Finset.sum_congr rfl
  intro i _
  simp only [selected,Bool.false_eq_true,if_false,occurs_toList]
  simp [occurs]

/-- The binomial leading coefficient in Section 7 is exactly the sum of the
first/second labels of the prescribed sites. -/
theorem label_leading_sum (a b : ℚ) (V : Finset GridPoint) :
    (∑ I ∈ V.powerset, a^I.card * b^(V \ I).card) = (a+b)^V.card := by
  convert Finset.sum_pow_mul_eq_add_pow a b V using 1
  apply Finset.sum_congr rfl
  intro I hi
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hi)]


/-- Quantitative form of the union inclusion estimate in Section 7, with the
error coming from the proved pattern law of the actual sampler. The geometric
hypotheses say that every labelling is feasible and has unit kernel. -/
theorem union_pattern_error {c n} (E : Construction c n) (law : PatternLaw E)
    (V : Finset GridPoint) (small : V.card ≤ R n)
    (compatible : ∀ I ⊆ V, PaperCompatible n (R n) I (V \ I))
    (unitKernel : ∀ I ⊆ V, PaperPattern.kernels n E.H I.toList (V \ I).toList = 1) :
    ((|(n:ℚ)^V.card * inclusion E true V - (E.α + E.β)^V.card|:ℚ):ℝ) ≤
      (2:ℝ)^V.card * ThirdLayer.PopulationTransfer.envelope n E.H V.card := by
  have each (I : Finset GridPoint) (hi : I ∈ V.powerset) :
      ((|(n:ℚ)^V.card * E.prob I.toList (V \ I).toList -
        E.α^I.card * E.β^(V \ I).card|:ℚ):ℝ) ≤ ThirdLayer.PopulationTransfer.envelope n E.H V.card := by
    have sub := Finset.mem_powerset.mp hi
    have size : I.card + (V \ I).card = V.card := by
      rw [Nat.add_comm,Finset.card_sdiff_add_card_eq_card sub]
    have estimate := law I.toList (V \ I).toList I.nodup_toList (V \ I).nodup_toList
      (by simpa only [Finset.length_toList,size] using small)
    simpa only [Finset.toList_toFinset,if_pos (compatible I sub),Finset.length_toList,
      size,unitKernel I sub,mul_one,ThirdLayer.PopulationTransfer.envelope] using estimate
  have identity : (n:ℚ)^V.card * inclusion E true V - (E.α + E.β)^V.card =
      ∑ I ∈ V.powerset, ((n:ℚ)^V.card * E.prob I.toList (V \ I).toList -
        E.α^I.card * E.β^(V \ I).card) := by
    rw [inclusion_union_by_labels,←label_leading_sum,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [identity]
  push_cast
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ I ∈ V.powerset, ThirdLayer.PopulationTransfer.envelope n E.H V.card := by
      apply Finset.sum_le_sum
      intro I hi
      simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using each I hi
    _ = _ := by simp


/-- Every colour assignment of a site set with no heavy-direction pair is
compatible with the actual two-stage sampler. -/
theorem partition_compatible {n r : ℕ} {V I : Finset GridPoint}
    (good : JointPattern.Grid.compatible n (SecondGeometry.directions r) V) (sub : I ⊆ V) :
    PaperCompatible n r I (V \ I) := by
  have newsub : V \ I ⊆ V := Finset.sdiff_subset
  have restrict (A : Finset GridPoint) (av : A ⊆ V) :
      JointPattern.Grid.compatible n (SecondGeometry.directions r) A :=
    ⟨av.trans good.1,fun u hu v hv ne => good.2 u (av hu) v (av hv) ne⟩
  refine ⟨Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx),restrict I sub,restrict _ newsub,?_⟩
  intro p hp u hu q _ v _ heavy _ _
  have distinct : p ≠ u := fun eq => (Finset.mem_sdiff.mp hp).2 (eq ▸ hu)
  exact (good.2 p (newsub hp) u (sub hu) distinct heavy).elim

/-- Single light-line sets in Section 7 satisfy this stronger no-heavy-pair
condition. The error is an actual property of the constructed population. -/
theorem fresh_union_error {c n} (E : Construction c n) (law : PatternLaw E)
    (V : Finset GridPoint) (small : V.card ≤ R n)
    (good : JointPattern.Grid.compatible n (SecondGeometry.directions (R n)) V) :
    ((|(n:ℚ)^V.card * inclusion E true V - (E.α + E.β)^V.card|:ℚ):ℝ) ≤
      (2:ℝ)^V.card * ThirdLayer.PopulationTransfer.envelope n E.H V.card := by
  apply union_pattern_error E law V small
  · exact fun I sub => partition_compatible good sub
  · intro I sub
    apply ThirdLayer.ThirdSpread.no_kernel_cost
    intro p hp u hu e on
    have pm := Finset.mem_sdiff.mp (Finset.mem_toList.mp hp)
    have um := Finset.mem_toList.mp hu
    have neq : p ≠ u := fun eq => pm.2 (eq ▸ um)
    apply good.2 p pm.1 u (sub um) neq
    exact ⟨good.1 pm.1,JointPattern.Grid.dir e,
      List.mem_toFinset.mpr (FirstSource.dirs_special E.window.positiveR e),
      (JointPattern.Grid.mem_carrier.mp on).2⟩

/-- The corresponding exact single-layer estimate. -/
theorem fresh_first_error {c n} (E : Construction c n) (law : PatternLaw E)
    (V : Finset GridPoint) (small : V.card ≤ R n)
    (good : JointPattern.Grid.compatible n (SecondGeometry.directions (R n)) V) :
    ((|(n:ℚ)^V.card * inclusion E false V - E.α^V.card|:ℚ):ℝ) ≤
      ThirdLayer.PopulationTransfer.envelope n E.H V.card := by
  have ok : PaperCompatible n (R n) V ∅ := by
    simpa only [Finset.sdiff_self] using partition_compatible good (Finset.Subset.refl V)
  have kernel : PaperPattern.kernels n E.H V.toList [] = 1 :=
    ThirdLayer.ThirdSpread.no_kernel_cost n E.H _ _ (by intro p hp; simp at hp)
  have est := law V.toList [] V.nodup_toList (by simp) (by simpa using small)
  simpa only [Finset.toList_toFinset,List.toFinset_nil,if_pos ok,Finset.length_toList,
    List.length_nil,Nat.add_zero,pow_zero,mul_one,kernel,inclusion_first,
    ThirdLayer.PopulationTransfer.envelope] using est

/-- Forbidden first-layer patterns have probability zero; this yields the sharp
upper estimate for arbitrary prescribed unions, without a no-heavy-pair premise. -/
theorem first_pattern_upper {c n} (E : Construction c n) (law : PatternLaw E)
    (a0 : 0 ≤ E.α) (V : Finset GridPoint) (small : V.card ≤ R n) :
    (((n:ℚ)^V.card * inclusion E false V : ℚ):ℝ) ≤
      (E.α:ℝ)^V.card + ThirdLayer.PopulationTransfer.envelope n E.H V.card := by
  have kernel : PaperPattern.kernels n E.H V.toList [] = 1 :=
    ThirdLayer.ThirdSpread.no_kernel_cost n E.H _ _ (by intro p hp; simp at hp)
  have est := law V.toList [] V.nodup_toList (by simp) (by simpa using small)
  by_cases ok : PaperCompatible n (R n) V ∅
  · have error : ((|(n:ℚ)^V.card * inclusion E false V-E.α^V.card|:ℚ):ℝ) ≤
        ThirdLayer.PopulationTransfer.envelope n E.H V.card := by
      simpa only [Finset.toList_toFinset,List.toFinset_nil,if_pos ok,Finset.length_toList,
        List.length_nil,Nat.add_zero,pow_zero,mul_one,kernel,inclusion_first,
        ThirdLayer.PopulationTransfer.envelope] using est
    rw [Rat.cast_abs,Rat.cast_sub,Rat.cast_pow] at error
    have bound := (le_abs_self _).trans error
    linarith only [bound]
  · have zero : inclusion E false V = 0 := by
      simpa only [Finset.toList_toFinset,List.toFinset_nil,if_neg ok,inclusion_first] using est
    rw [zero,mul_zero,Rat.cast_zero]
    have pos : (0:ℝ) ≤ (E.α:ℝ)^V.card := by exact_mod_cast pow_nonneg a0 V.card
    exact add_nonneg pos (by unfold ThirdLayer.PopulationTransfer.envelope; positivity)

/-- An upper estimate remains valid when some colour assignments are forbidden.
Their actual probability is zero and their nonnegative leading term can simply
be retained in the binomial upper bound. -/
theorem union_pattern_upper {c n} (E : Construction c n) (law : PatternLaw E)
    (a0 : 0 ≤ E.α) (b0 : 0 ≤ E.β)
    (V : Finset GridPoint) (small : V.card ≤ R n)
    (unitKernel : ∀ I ⊆ V, PaperPattern.kernels n E.H I.toList (V \ I).toList = 1) :
    ((n:ℚ)^V.card * inclusion E true V : ℚ) ≤
      (E.α + E.β)^V.card +
        (2:ℝ)^V.card * ThirdLayer.PopulationTransfer.envelope n E.H V.card := by
  have each (I : Finset GridPoint) (hi : I ∈ V.powerset) :
      (((n:ℚ)^V.card * E.prob I.toList (V \ I).toList : ℚ):ℝ) ≤
        ((E.α^I.card * E.β^(V \ I).card:ℚ):ℝ) +
          ThirdLayer.PopulationTransfer.envelope n E.H V.card := by
    have sub := Finset.mem_powerset.mp hi
    have size : I.card + (V \ I).card = V.card := by
      rw [Nat.add_comm,Finset.card_sdiff_add_card_eq_card sub]
    have estimate := law I.toList (V \ I).toList I.nodup_toList (V \ I).nodup_toList
      (by simpa only [Finset.length_toList,size] using small)
    by_cases ok : PaperCompatible n (R n) I (V \ I)
    · have error : ((|(n:ℚ)^V.card * E.prob I.toList (V \ I).toList -
          E.α^I.card * E.β^(V \ I).card|:ℚ):ℝ) ≤
          ThirdLayer.PopulationTransfer.envelope n E.H V.card := by
        simpa only [Finset.toList_toFinset,if_pos ok,Finset.length_toList,size,
          unitKernel I sub,mul_one,ThirdLayer.PopulationTransfer.envelope] using estimate
      rw [Rat.cast_abs,Rat.cast_sub] at error
      have bound := (le_abs_self _).trans error
      linarith only [bound]
    · have zero : E.prob I.toList (V \ I).toList = 0 := by
        simpa only [Finset.toList_toFinset,if_neg ok] using estimate
      rw [zero,mul_zero,Rat.cast_zero]
      have pos : (0:ℝ) ≤ ((E.α^I.card * E.β^(V \ I).card:ℚ):ℝ) := by
        exact_mod_cast mul_nonneg (pow_nonneg a0 _) (pow_nonneg b0 _)
      exact add_nonneg pos (by unfold ThirdLayer.PopulationTransfer.envelope; positivity)
  have total := Finset.sum_le_sum each
  simp only [←Rat.cast_sum,←Finset.mul_sum,←inclusion_union_by_labels,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] at total
  rw [label_leading_sum] at total
  simpa only [Rat.cast_pow,Rat.cast_add] using total

/-- No pair of prescribed sites is joined in one of the four special directions. -/
def noSpecial (V : Finset GridPoint) : Prop :=
  ∀p∈V,∀u∈V,p≠u → ∀e : JointPattern.Grid.Dir,
    ¬RootTestGeometry.parallel (JointPattern.Grid.dir e) p u

theorem noSpecial_unit_kernel {n H} {V I : Finset GridPoint}
    (safe : noSpecial V) (sub : I ⊆ V) :
    PaperPattern.kernels n H I.toList (V \ I).toList = 1 := by
  apply ThirdLayer.ThirdSpread.no_kernel_cost
  intro p hp u hu e on
  have pm := Finset.mem_sdiff.mp (Finset.mem_toList.mp hp)
  have um := Finset.mem_toList.mp hu
  exact safe p pm.1 u (sub um) (fun eq => pm.2 (eq ▸ um)) e
    (JointPattern.Grid.mem_carrier.mp on).2

/-- This is the sharp leading-coefficient upper estimate required for pairs of
light four-sets in the second moment, even when their union has heavy chords. -/
theorem nonspecial_union_upper {c n} (E : Construction c n) (law : PatternLaw E)
    (a0 : 0 ≤ E.α) (b0 : 0 ≤ E.β)
    (V : Finset GridPoint) (small : V.card ≤ R n) (safe : noSpecial V) :
    ((n:ℚ)^V.card * inclusion E true V : ℚ) ≤
      (E.α + E.β)^V.card +
        (2:ℝ)^V.card * ThirdLayer.PopulationTransfer.envelope n E.H V.card :=
  union_pattern_upper E law a0 b0 V small (fun _ sub => noSpecial_unit_kernel safe sub)

end
end NoFourCircle.DeletionConcentration
