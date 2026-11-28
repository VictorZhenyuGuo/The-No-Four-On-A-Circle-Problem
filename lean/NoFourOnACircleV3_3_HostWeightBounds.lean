import NoFourOnACircleV3_3_HostPattern

/-! # Uniform deterministic bounds for every host-weight polynomial -/
namespace NoFourCircle.HostWeightBounds
open JointPattern JointPattern.Grid RootTestGeometry HostFreePattern HostPattern HostKernel
noncomputable section
open scoped BigOperators

private theorem line_bounds (n : ℕ) (host ds M : Finset GridPoint) {H : ℚ} (hh : 2 < H)
    (valid : compatible n ds M) (l : Line) (heavy : dir l.direction ∈ ds) :
    let x := 1 + ∑ u ∈ (HostFreePattern.slot n host H l).line,
      (HostFreePattern.slot n host H l).coeff u * event M {u}
    0 ≤ x ∧ x ≤ H := by
  classical
  have one := matched_carrier l heavy valid
  by_cases ex : (l.carrier n ∩ M).Nonempty
  · obtain ⟨u, hu⟩ := ex
    obtain ⟨hc, hm⟩ := Finset.mem_inter.mp hu
    dsimp only [HostFreePattern.slot]
    rw [Finset.sum_eq_single_of_mem u hc]
    · by_cases allowed : u ∈ host
      · by_cases same : u = l.root
        · simp [same]; linarith
        · simp only [if_pos allowed, if_neg same, event, Finset.singleton_subset_iff, hm, if_true, mul_one]
          have bounds := host_kernel_bounds n host hh (dir l.direction) l.root u
          constructor <;> linarith only [bounds.1, bounds.2]
      · simp [event, hm, allowed]; linarith
    · intro v hv ne
      have off : v ∉ M := fun h => ne
        (Finset.card_le_one_iff.mp one (Finset.mem_inter.mpr ⟨hv,h⟩) hu)
      simp [event, off]
  · have zero : (∑ u ∈ (HostFreePattern.slot n host H l).line,
        (HostFreePattern.slot n host H l).coeff u * event M {u}) = 0 :=
      Finset.sum_eq_zero (by
        intro u hu
        have off : u ∉ M := fun hm => ex ⟨u, Finset.mem_inter.mpr ⟨hu,hm⟩⟩
        simp [event, off])
    dsimp only
    rw [zero, add_zero]
    constructor <;> linarith

theorem weight_bounds (n : ℕ) (host ds M : Finset GridPoint) {H : ℚ} (hh : 2 < H)
    (valid : compatible n ds M) (ls : List Line) (heavy : ∀ l ∈ ls, dir l.direction ∈ ds) :
    0 ≤ HostPattern.allWeight n host H M ls ∧ HostPattern.allWeight n host H M ls ≤ H^ls.length := by
  induction ls with
  | nil => simp [HostPattern.allWeight, weight]
  | cons l ls ih =>
    obtain ⟨nn, up⟩ := line_bounds n host ds M hh valid l (heavy l (.head _))
    obtain ⟨tailnn, tailup⟩ := ih (fun k hk => heavy k (.tail _ hk))
    change 0 ≤ _ * HostPattern.allWeight n host H M ls ∧
      _ * HostPattern.allWeight n host H M ls ≤ H^(ls.length + 1)
    rw [pow_succ, mul_comm (H^ls.length)]
    exact ⟨mul_nonneg nn tailnn, mul_le_mul up tailup tailnn (by linarith)⟩

end
end NoFourCircle.HostWeightBounds
