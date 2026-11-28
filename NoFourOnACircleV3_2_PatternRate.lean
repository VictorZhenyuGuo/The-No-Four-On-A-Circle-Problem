import NoFourOnACircleV3_2_FullPattern
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Normalization of the additive two-layer error
The estimate keeps the clipping loss separate from the matching error. In
particular it also applies if one of the pinned kernels is zero. -/
namespace NoFourCircle.PaperPattern
open JointPattern.Grid RootTestVariance RowConditional

private theorem weight_budget (H : ℚ) (a b : ℕ) (h : 2<H) :
    H^a*(1+H)^b≤(1+H)^(a+b) := by
  rw [pow_add]
  gcongr
  linarith

theorem kernel_budget (n : ℕ) (I Q : List GridPoint) {H : ℚ} (h : 2<H) :
    0≤kernels n H I Q ∧ kernels n H I Q≤((1+H)^4)^Q.length := by
  classical
  let p:=splitLines n I.toFinset (Q.flatMap rootLines)
  have l:= (split_spec n I.toFinset (Q.flatMap rootLines)).1.length_eq
  simp only [List.length_append,List.length_map,root_lines_length] at l
  have a : p.1.length≤4*Q.length := by dsimp [p];omega
  obtain ⟨lo,hi⟩:=pin_bounds n h p.1
  refine ⟨lo,hi.trans ?_⟩
  rw [←pow_mul]
  exact (pow_le_pow_left₀ (by linarith) (by linarith : H≤1+H) _).trans
    (pow_le_pow_right₀ (by linarith) a)

set_option maxHeartbeats 900000 in
theorem error_budget (n cap : ℕ) (ds I Q : List GridPoint) (μ H ε : ℚ)
    (hp : 2<H) (mp : 0≤μ) (ep : 0≤ε) :
    error n cap ds I Q μ H ε ≤ μ^I.length*((1+H)^4)^Q.length*
      (ε+(4*Q.length:ℕ)*((3*(cap*(ds.toFinset.card+1+1):ℕ):ℚ)+1)*H*μ) := by
  classical
  let p:=splitLines n I.toFinset (Q.flatMap rootLines)
  have l:= (split_spec n I.toFinset (Q.flatMap rootLines)).1.length_eq
  simp only [List.length_append,List.length_map,root_lines_length] at l
  have len : p.1.length+p.2.length=4*Q.length := l.symm
  let c : ℚ := 3*(cap*(ds.toFinset.card+1+1):ℕ)
  let f : ℚ := p.2.length
  have T : f≤(4*Q.length:ℕ) := by dsimp only [f];exact_mod_cast (show p.2.length≤4*Q.length by omega)
  have c0 : 0≤c := by dsimp [c];positivity
  have f0 : 0≤f := Nat.cast_nonneg _
  have h0 : 0≤H := by linarith
  have one : 1≤(1+H)^p.2.length := one_le_pow₀ (by linarith)
  have ext := le_mul_of_one_le_left (show 0≤f*(μ*H) by positivity) one
  have siz := mul_le_mul_of_nonneg_right T (show 0≤(c+1)*H*μ by positivity)
  have tot : ε+f*(c*H*μ)+f*(μ*H)≤ε+(4*Q.length:ℕ)*(c+1)*H*μ := by linarith only [siz]
  have prod := weight_budget H p.1.length p.2.length hp
  rw [len,pow_mul] at prod
  change H^p.1.length*μ^I.length*((1+H)^p.2.length*(ε+f*(c*H*μ))+f*(μ*H))≤_
  calc
    _ ≤ H^p.1.length*μ^I.length*((1+H)^p.2.length*(ε+f*(c*H*μ))+(1+H)^p.2.length*(f*(μ*H))) :=
      mul_le_mul_of_nonneg_left (add_le_add_right ext _) (by positivity)
    _ = μ^I.length*(H^p.1.length*(1+H)^p.2.length)*(ε+f*(c*H*μ)+f*(μ*H)) := by ring
    _ ≤ μ^I.length*((1+H)^4)^Q.length*(ε+(4*Q.length:ℕ)*(c+1)*H*μ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left prod (by positivity)) tot (by positivity) (by positivity)

/-- From the finite, unnormalized joint inequality to the manuscript's
normalization by n^(i+q). No division by either the prior probability or
the pinned kernel is used. -/
theorem normalize {n μ S W γ e a loss prior K err J : ℚ} {i q : ℕ}
    (n0 : 0≤n) (m0 : 0≤μ) (s0 : 0≤S) (wp : 0<W) (a0 : 0≤a)
    (ep : 0≤e ∧ e≤1) (lp : 0≤loss)
    (alpha : n*μ≤1) (beta : n*S/W≤1) (priorCap : prior≤2*μ^i)
    (weight : K≤W^q) (errCap : err≤μ^i*W^q*a)
    (pin : γ=μ^i*K)
    (joint : |J-(S/W)^q*γ|≤S^q*((1+e)*(err/W^q)+e*(γ/W^q)+prior*loss)) :
    |n^(i+q)*J-(n*μ)^i*(n*S/W)^q*K| ≤ W^q*(2*a+e+2*loss) := by
  subst γ
  have nn : 0≤(n*μ)^i := pow_nonneg (mul_nonneg n0 m0) _
  have aa : (n*μ)^i≤1 := pow_le_one₀ (mul_nonneg n0 m0) alpha
  have cap : n*S≤W := (div_le_one wp).mp beta
  have ww : 0<W^q := pow_pos wp _
  have bw : (n*S)^q≤W^q := pow_le_pow_left₀ (mul_nonneg n0 s0) cap _
  have h1 : err/W^q≤μ^i*a := (div_le_iff₀ ww).mpr (by linarith only [errCap])
  have h2 : μ^i*K/W^q≤μ^i := (div_le_iff₀ ww).mpr (mul_le_mul_of_nonneg_left weight (pow_nonneg m0 _))
  have h3 : (1+e)*(err/W^q)+e*(μ^i*K/W^q)+prior*loss ≤ μ^i*(2*a+e+2*loss) := by
    have z1 := (mul_le_mul_of_nonneg_left h1 (by linarith [ep.1] : 0≤1+e)).trans
      (mul_le_mul_of_nonneg_right (show 1+e≤2 by linarith [ep.2]) (mul_nonneg (pow_nonneg m0 _) a0))
    have z2 := mul_le_mul_of_nonneg_left h2 ep.1
    have z3 := mul_le_mul_of_nonneg_right priorCap lp
    linarith only [z1,z2,z3]
  have norm : (n*μ)^i*(n*S/W)^q*K=n^(i+q)*((S/W)^q*(μ^i*K)) := by
    rw [pow_add,show n*S/W=n*(S/W) by ring,mul_pow,mul_pow];ring
  rw [norm,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg n0 _)]
  calc
    _ ≤ n^(i+q)*(S^q*(μ^i*(2*a+e+2*loss))) :=
      mul_le_mul_of_nonneg_left (joint.trans (mul_le_mul_of_nonneg_left h3 (pow_nonneg s0 _))) (pow_nonneg n0 _)
    _ = (n*μ)^i*(n*S)^q*(2*a+e+2*loss) := by rw [pow_add,mul_pow,mul_pow];ring
    _ ≤ W^q*(2*a+e+2*loss) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith [ep.1])
      exact (mul_le_of_le_one_left (pow_nonneg (mul_nonneg n0 s0) _) aa).trans bw

end NoFourCircle.PaperPattern
