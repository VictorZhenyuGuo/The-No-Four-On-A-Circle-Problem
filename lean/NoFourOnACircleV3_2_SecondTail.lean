import NoFourOnACircleV3_2_SecondLaw

namespace NoFourCircle.SecondGraph
open FirstLineGraph FirstDirections FiniteTypedHypergraph NibbleProcess NibbleSchedule PaperScale SecondMatching
noncomputable section

theorem failed_degree_mass {n : ℕ} (w : Window n) (old : Finset (Site n)) (H σ : ℚ)
    (hp : 2<H) (hs : 0≤σ ∧ σ≤1) :
    (failMass old H σ hp:ℝ) ≤ (G₂ n old).vertexCount *
      Real.exp (-(σ:ℝ)^2*((1/(2*(R n:ℝ))^2)*(n:ℝ)/(W H:ℝ))/8) := by
  let θ : ℚ := 1/(2*(R n:ℚ))^2
  have floor i : θ≤coeff (R n) i := by
    have t := (type_range w.positiveR i).1
    rw [←coeff_cast] at t
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [θ,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] using t
  have a := clipped_thinning_tail (G₂ n old) (candidates old) (rootWeight H old) (W H) n σ
    (pow_pos (by linarith) _) (Nat.cast_nonneg _) hs (coeff (R n)) θ (by dsimp [θ];positivity)
    floor (root_bound H hp old)
  simpa only [failMass,eligible,coin,D₂,θ,Rat.cast_natCast,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,
    Rat.cast_ofNat,Rat.cast_one] using a

theorem empty_pass {n : ℕ} (old : Finset (Site n)) (D : ℝ) (dp : 0≤D) : passes old D []=true := by
  classical
  apply decide_eq_true
  intro v
  have zero : (subgraph (G₂ n old) []).degree v=0 := by rw [residual_degree];simp [liveDegree,kept]
  rw [zero,Nat.cast_zero]
  have c : 0≤pairedTheta (R n) ((G₂ n old).vertexType v) := by
    dsimp only [pairedTheta];split <;> dsimp only [lineCap,axisCap] <;> positivity
  exact mul_nonneg c dp

theorem actual_intensity {n : ℕ} (w : Window n) (old : Finset (Site n)) (D : ℝ)
    (code : (G₂ n old).CodegreeCap (codeCap n))
    (lo : (n:ℝ)^(98/100:ℝ)≤D) (hi : D≤2*n) :
    let S := paperIntensity n (List.finRange (2*(inventory (R n)).length)) (pairedTheta (R n)) D
    0≤S ∧ 1-12*(n:ℝ)^(-(1/100000):ℝ)≤D*(S:ℝ) ∧ D*(S:ℝ)≤1-2*(n:ℝ)^(-(1/100000):ℝ) := by
  have pass:=empty_pass old D ((Real.rpow_nonneg (by positivity) _).trans lo)
  have h:=intensity_original w (original_data w old [] D pass code lo hi).2.2
  have s:= (actual_uniform w old D code lo hi [] pass).1
  simpa only [slot_list] using And.intro s h

end
end NoFourCircle.SecondGraph
