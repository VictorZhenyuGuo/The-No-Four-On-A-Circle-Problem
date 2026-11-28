import NoFourOnACircleV3_2_GridClipping
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr

/-! # Size of the second-layer conditional clipping error -/
namespace NoFourCircle.OldHistoryClipping
open RootTestVariance RootTestGeometry RowConditional

def varianceBudget (n m j : ℕ) (ε H : ℚ) :=
  27000*(1+(m:ℚ))^2*(144*H^5*(1+(j:ℚ))^5)^2 * (ε*(n:ℚ)^2+n)

private theorem cost_estimate (n m : ℕ) (H μ ε j A a N : ℚ)
    (np : 1≤n) (ep : 0≤ε ∧ 2*ε≤1) (hp : 0≤H) (jp : 0≤j)
    (a0 : 0≤a) (a1 : a≤144*H^5) (Adef : A=(1+j)^5*a)
    (n0 : 0≤N*μ) (ns : N*μ≤j*m) :
    2*varianceCost n m ε A+2*(((1+j)^5+N*μ)*(6*a))^2 ≤
      27000*(1+(m:ℚ))^2*(144*H^5*(1+j)^5)^2 * (ε*(n:ℚ)^2+n) := by
  let M : ℚ := m
  let x : ℚ := n
  let P := (1+j)^5
  let Amax := 144*H^5*P
  have m0 : 0≤M := Nat.cast_nonneg m
  have x1 : 1≤x := by dsimp [x];exact_mod_cast np
  have x0 : 0≤x := by linarith
  have e0 : 0≤ε := ep.1
  have p1 : 1≤P := one_le_pow₀ (by linarith : 1≤1+j)
  have jP : j≤P := by
    calc j≤1+j := by linarith
         _ ≤ _ := by exact le_self_pow₀ (by linarith) (by decide : 5≠0)
  have amax0 : 0≤Amax := by dsimp [Amax,P];positivity
  have A0 : 0≤A := by rw [Adef];positivity
  have Ale : A≤Amax := by
    rw [Adef,mul_comm]
    exact mul_le_mul_of_nonneg_right a1 (by positivity)
  have sq : A^2≤Amax^2 := by gcongr
  have mid : ((1+j)^5+N*μ)*(6*a) ≤ 6*(1+M)*Amax := by
    have left : (1+j)^5+N*μ≤(1+M)*P := by
      have h := mul_le_mul_of_nonneg_right jP m0
      change N*μ≤j*M at ns
      dsimp only [P] at *
      linarith
    calc _ ≤ ((1+M)*P)*(6*(144*H^5)) :=
              mul_le_mul left (mul_le_mul_of_nonneg_left a1 (by norm_num))
                (by positivity) (mul_nonneg (by linarith) (by positivity))
         _ = _ := by dsimp [Amax];ring
  have mid0 : 0≤((1+j)^5+N*μ)*(6*a) := mul_nonneg (by positivity) (by positivity)
  have midsq := pow_le_pow_left₀ mid0 mid 2
  let K := (1+M)^2*Amax^2
  have k0 : 0≤K := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have mo : 1≤(1+M)^2 := by nlinarith [sq_nonneg M]
  have m2 : M≤(1+M)^2 := by nlinarith [sq_nonneg M]
  have base : A^2≤K := sq.trans (le_mul_of_one_le_left (sq_nonneg _) mo)
  have rank : M*A^2≤K := mul_le_mul m2 sq (sq_nonneg _) (sq_nonneg _)
  have raw : 2*varianceCost n m ε A ≤ 864*ε*x^2*K+24840*x*K := by
    have h1 := mul_le_mul_of_nonneg_left base (show 0≤864*ε*x^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul (show 180*(1+8*ε)≤900 by linarith)
      rank (by positivity) (by norm_num)) (show 0≤2*x by positivity)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul (show 1152*(4+12*ε)≤11520 by linarith)
      base (sq_nonneg _) (by norm_num)) (show 0≤2*x by positivity)
    change 2*(432*ε*A^2*x^2+180*(1+8*ε)*M*A^2*x+1152*(4+12*ε)*A^2*x)≤_
    linarith only [h1,h2,h3]
  have rest : (((1+j)^5+N*μ)*(6*a))^2≤36*K := by dsimp [K];linarith only [midsq]
  have Kx : K≤x*K := le_mul_of_one_le_left k0 x1
  have kn : 0≤ε*x^2*K := by positivity
  change _≤27000*(1+M)^2*Amax^2*(ε*x^2+x)
  have eq : 27000*(1+M)^2*Amax^2*(ε*x^2+x)=27000*K*(ε*x^2+x) := by dsimp [K];ring
  rw [eq]
  nlinarith only [raw,rest,Kx,kn,mul_nonneg x0 k0]

theorem GridTest.cost_bound {H : ℚ} (test : GridTest H) (n : ℕ) (dirs J : List GridPoint) (μ ε : ℚ)
    (hn : 1≤n) (hh : 0≤H) (hm : 0≤μ) (ep : 0≤ε ∧ 2*ε≤1) (small : (n:ℚ)*μ≤1)
    (nz : ∀d∈dirs, d.x≠0 ∨ d.y≠0) :
    test.cost n dirs J μ ε ≤ varianceBudget n dirs.length J.length ε H := by
  let a := (match test with | .line ..=>(64:ℚ) | .axis ..=>144)*H^5
  have lim : (neighborhood n dirs J).length*μ≤(J.length:ℚ)*dirs.length := by
    have r := Rat.natCast_le_natCast.mpr (neighborhood_size n dirs J nz)
    push_cast at r
    have l := mul_le_mul_of_nonneg_right r hm
    have s := mul_le_mul_of_nonneg_left small (show 0≤(J.length:ℚ)*dirs.length by positivity)
    linarith only [l,s]
  have a0 : 0≤a := by cases test <;> simp only [a] <;> positivity
  have a1 : a≤144*H^5 := by cases test <;> simp only [a] <;> nlinarith only [pow_nonneg hh 5]
  unfold GridTest.cost varianceBudget
  push_cast
  apply cost_estimate n dirs.length H μ ε J.length _ a _ hn ep hh (Nat.cast_nonneg _) a0 a1 rfl
     (mul_nonneg (Nat.cast_nonneg _) hm) lim

/-- Purely numerical conversion of the verified variance bound at the
manuscript's σ=n^(-1/20) and relative error ε≤n^(-1/2). -/
theorem clipping_exponent (n factor θ ε : ℝ) (nn : 1≤n) (fp : 0≤factor) (tp : 0<θ)
    (err : ε≤n^(-(1/2):ℝ)) :
    factor*(ε*n^2+n)/(n*n^(-(1/20):ℝ)*θ/2)^2 ≤
      8*factor/θ^2*n^(-(2/5):ℝ) := by
  have np : 0<n := by linarith
  have nbase : n≤n^((3/2):ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le nn (by norm_num : (1:ℝ)≤3/2)
  have rate : ε*n^2+n≤2*n^((3/2):ℝ) := by
    have e := mul_le_mul_of_nonneg_right err (sq_nonneg n)
    rw [show n^(-(1/2):ℝ)*n^2=n^((3/2):ℝ) by
      conv_lhs => rhs;rw [←Real.rpow_natCast]
      rw [←Real.rpow_add np];norm_num] at e
    linarith
  have a := mul_le_mul_of_nonneg_left rate fp
  let σ := n^(-(1/20):ℝ)
  have sp : 0<σ := Real.rpow_pos_of_pos np _
  rw [div_le_iff₀ (sq_pos_of_pos (show 0<n*σ*θ/2 by positivity))]
  have m : n^(-(2/5):ℝ)*(n*σ)^2=n^((3/2):ℝ) := by
    dsimp [σ];rw [mul_pow,show (n^(-(1/20):ℝ))^2=n^((-(1/20):ℝ)*2) by
      rw [Real.rpow_mul np.le];norm_num]
    rw [mul_comm (n^2),←mul_assoc,←Real.rpow_add np]
    conv_lhs => rhs;rw [←Real.rpow_natCast]
    rw [←Real.rpow_add np];norm_num
  calc
    _ ≤ factor*(2*n^((3/2):ℝ)) := a
    _ = _ := by rw [←m];field_simp;ring

end NoFourCircle.OldHistoryClipping
