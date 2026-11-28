import NoFourOnACircleV3_3_HostThirdModel

/-! # Total compensation loss with the host density prefactor

Repeated occurrences of an axis are counted with multiplicity.  The
argument needs no independence between the marks or between their axes.
-/
namespace NoFourCircle.HostThird
open FractionalClipping ProjectionMass
noncomputable section

private theorem total_scale {Ω : Type} (xs : List Ω) (f : Ω → ℚ) (c : ℚ) :
    total xs (fun o => c * f o) = c * total xs f :=
  List.sum_map_mul_left xs f c

/-- The host version of the positive-part projection loss.  The weights
already include the prefactor f, so their axis projection is bounded by fU. -/
theorem compensated_loss {Ω A : Type} [DecidableEq A]
    (xs : List Ω) (w : Ω → ℚ) (marks : Ω → List A) (labels : List A)
    (f : ℚ) (a U : A → ℚ) (half : (1/2 : ℚ) ≤ f)
    (nd : labels.Nodup) (cover : ∀ o ∈ xs, ∀ t ∈ marks o, t ∈ labels)
    (nonnegative : ∀ o ∈ xs, 0 ≤ w o)
    (occupancy : ∀ t ∈ labels, 0 ≤ a t ∧ a t ≤ 1 ∧ a t ≤ U t)
    (projection : ∀ t ∈ labels, projected xs w marks t ≤ f * U t) :
    let b := fun t => (1 - a t) / denseCapDen f (a t) (U t)
    total xs (fun o => w o * (1 - retained b (marks o))) ≤
      total labels (fun t => max (f * U t + a t - 1) 0) := by
  let b := fun t => (1 - a t) / denseCapDen f (a t) (U t)
  have denominator (t : A) : capDen (a t) (2 * (f * U t)) = denseCapDen f (a t) (U t) := by
    unfold capDen denseCapDen
    congr 1
    ring
  have lower (t : A) (ht : t ∈ labels) : a t ≤ 2 * (f * U t) := by
    obtain ⟨az, _, au⟩ := occupancy t ht
    have uz := az.trans au
    have mul := mul_le_mul_of_nonneg_right half uz
    linarith
  have vacancies (t : A) (ht : t ∈ labels) :
      0 ≤ (1-a t) / capDen (a t) (2*(f*U t)) ∧
      (1-a t) / capDen (a t) (2*(f*U t)) ≤ 1 := by
    rw [denominator]
    obtain ⟨az, a1, au⟩ := occupancy t ht
    have v := dense_vacancy_cap f (a t) (U t) half az a1 au
    simpa only [div_eq_mul_inv, one_mul] using And.intro v.2.2.2.1 v.2.2.2.2.1
  have projections (t : A) (ht : t ∈ labels) :
      projected xs (fun o => 2*w o) marks t ≤ 2*(f*U t) := by
    have eq : projected xs (fun o => 2*w o) marks t = 2 * projected xs w marks t := by
      unfold projected
      simp only [mul_assoc, total_scale]
    rw [eq]
    exact mul_le_mul_of_nonneg_left (projection t ht) (by norm_num)
  have bound := ProjectionMass.compensated_loss xs (fun o => 2*w o) marks labels a
    (fun t => 2*(f*U t)) nd cover
    (fun o ho => mul_nonneg (by norm_num) (nonnegative o ho)) lower vacancies projections
  dsimp only at bound
  simp_rw [denominator] at bound
  change total xs (fun o => (2*w o)*(1-retained b (marks o))) ≤
    total labels (fun t => max (2*(f*U t)+2*a t-2) 0) at bound
  have left : total xs (fun o => (2*w o)*(1-retained b (marks o))) =
      2*total xs (fun o => w o*(1-retained b (marks o))) := by
    simp only [mul_assoc, total_scale]
  have right : total labels (fun t => max (2*(f*U t)+2*a t-2) 0) =
      2*total labels (fun t => max (f*U t+a t-1) 0) := by
    rw [←total_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    rw [show 2*(f*U t)+2*a t-2 = 2*(f*U t+a t-1) by ring]
    simpa only [mul_zero] using
      (mul_max_of_nonneg (f*U t+a t-1) 0 (by norm_num : (0:ℚ) ≤ 2)).symm
  rw [left, right] at bound
  dsimp only
  linarith

end
end NoFourCircle.HostThird
