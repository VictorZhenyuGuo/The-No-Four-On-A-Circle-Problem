import NoFourOnACircleV3_3_TotientMoebius

namespace NoFourCircle.TotientQuantitative
open Filter Finset
open scoped Topology ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 2000000

/-- Summation over the positive integers h <= x, with a real cutoff. -/
def summatoryReal (x : ℝ) : ℝ := summatory ⌊x⌋₊

theorem real_cutoff_membership (x : ℝ) (xp : 0≤x) (h : ℕ) :
    h∈Icc 1 ⌊x⌋₊ ↔ 1≤h ∧ (h:ℝ)≤x := by
  rw [Finset.mem_Icc,Nat.le_floor_iff xp]

theorem floor_division (x : ℝ) (d : ℕ) : ⌊x/(d:ℝ)⌋₊=⌊x⌋₊/d := by
  obtain rfl|dp := d.eq_zero_or_pos
  · simp
  nth_rw 2 [←div_mul_cancel₀ (a:=x) (b:=(d:ℝ)) (by positivity)]
  rw [Nat.mul_cast_floor_div_cancel (Nat.ne_zero_of_lt dp)]

/-- Literal Möbius formula at a real cutoff, including its floor x/d. -/
theorem moebius_square_identity_real (x : ℝ) (xp : 1≤x) :
    summatoryReal x=(1+∑d∈Icc 1 ⌊x⌋₊,(μ d:ℝ)*(⌊x/(d:ℝ)⌋₊:ℝ)^2)/2 := by
  have np : 1≤⌊x⌋₊ := Nat.le_floor (by exact_mod_cast xp)
  have h := moebius_square_identity ⌊x⌋₊ np
  simp only [floor_division] at ⊢
  dsimp only [summatoryReal]
  linarith only [h]

theorem floor_square_error (x : ℝ) (xp : 0≤x) :
    |(⌊x⌋₊:ℝ)^2-x^2|≤2*x := by
  have lo := Nat.floor_le xp
  have hi := Nat.lt_floor_add_one x
  have nn : (0:ℝ)≤⌊x⌋₊ := Nat.cast_nonneg _
  have square : (⌊x⌋₊:ℝ)^2≤x^2 := sq_le_sq₀ nn xp |>.mpr lo
  rw [abs_of_nonpos (sub_nonpos.mpr square)]
  have a : 0≤(x-(⌊x⌋₊:ℝ)) := by linarith only [lo]
  have b : x-(⌊x⌋₊:ℝ)≤1 := by linarith only [hi]
  have bound := mul_le_mul_of_nonneg_right b (add_nonneg xp nn)
  nlinarith only [bound,lo]

/-- Explicit real-cutoff bound, stronger than the stated O(x log(2x)). -/
theorem summatory_real_error (x : ℝ) (xp : 1≤x) :
    |summatoryReal x-3/Real.pi^2*x^2|≤16*x*Real.log (2*x) := by
  let n := ⌊x⌋₊
  have x0 : 0<x := by linarith
  have np : 1≤n := Nat.le_floor (by exact_mod_cast xp)
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have nx : (n:ℝ)≤x := Nat.floor_le x0.le
  have lnx : Real.log n≤Real.log x := Real.log_le_log npos nx
  have ln : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast np)
  have lx : 0≤Real.log x := Real.log_nonneg xp
  have naterr := summatory_error n np
  have floorerr := floor_square_error x x0.le
  have cn : 0≤3/Real.pi^2 := by positivity
  have pi1 : 1≤Real.pi^2 := by nlinarith only [Real.two_le_pi]
  have c3 : 3/Real.pi^2≤3 := (div_le_iff₀ (pow_pos Real.pi_pos 2)).mpr (by linarith only [pi1])
  have log2 : (1/2:ℝ)≤Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have l2x : Real.log (2*x)=Real.log 2+Real.log x := Real.log_mul (by norm_num) x0.ne'
  have floorpart : |(3/Real.pi^2)*((n:ℝ)^2-x^2)|≤6*x := by
    rw [abs_mul,abs_of_nonneg cn]
    calc
      _ ≤ (3/Real.pi^2)*(2*x) := mul_le_mul_of_nonneg_left floorerr cn
      _ ≤ 3*(2*x) := mul_le_mul_of_nonneg_right c3 (by positivity)
      _ = _ := by ring
  have natpart : (n:ℝ)*(2+Real.log n)≤x*(2+Real.log x) :=
    mul_le_mul nx (by linarith only [lnx]) (by positivity) x0.le
  have tri := abs_add_le (summatory n-(3/Real.pi^2)*(n:ℝ)^2)
    ((3/Real.pi^2)*((n:ℝ)^2-x^2))
  have identity : summatoryReal x-(3/Real.pi^2)*x^2=
    (summatory n-(3/Real.pi^2)*(n:ℝ)^2)+((3/Real.pi^2)*((n:ℝ)^2-x^2)) := by
    dsimp only [summatoryReal,n]
    ring
  rw [identity]
  have scalar : 8+Real.log x≤16*Real.log (2*x) := by rw [l2x];linarith only [log2,lx]
  have scaled := mul_le_mul_of_nonneg_left scalar x0.le
  nlinarith only [tri,floorpart,naterr,natpart,scaled]

/-- The exact asymptotic notation used in the manuscript. -/
theorem summatory_real_bigO :
    (fun x : ℝ=>summatoryReal x-3/Real.pi^2*x^2) =O[atTop]
      (fun x : ℝ=>x*Real.log (2*x)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨16,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x xp
  have nn : 0≤x*Real.log (2*x) := by
    apply mul_nonneg (by linarith only [xp])
    apply Real.log_nonneg
    linarith only [xp]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg nn]
  simpa only [mul_assoc] using summatory_real_error x xp

end
end NoFourCircle.TotientQuantitative
