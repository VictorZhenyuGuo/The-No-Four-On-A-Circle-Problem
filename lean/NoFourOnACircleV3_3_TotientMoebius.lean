import NoFourOnACircleV3_3_TotientQuantitativeBounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace NoFourCircle.TotientQuantitative
open Filter Finset
open scoped Topology ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 2000000

/-- Exact finite reindexing of divisor pairs below a height cutoff. -/
theorem divisor_hyperbola (N : ℕ) (f : ℕ→ℕ→ℝ) :
    (∑n∈Icc 1 N,∑p∈n.divisorsAntidiagonal,f p.1 p.2)=
      ∑d∈Icc 1 N,∑k∈Icc 1 (N/d),f d k := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  apply Finset.sum_bij (fun x _=>⟨x.2.1,x.2.2⟩)
  · rintro ⟨n,⟨d,k⟩⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨np,nb⟩,eq,nz⟩:=hx
    have dp : 0<d := by
      by_contra h
      have z:d=0:=by omega
      rw [z,zero_mul] at eq
      omega
    have kp : 0<k := by
      by_contra h
      have z:k=0:=by omega
      rw [z,mul_zero] at eq
      omega
    have dn : d≤n := by rw [←eq];exact Nat.le_mul_of_pos_right d kp
    refine ⟨⟨by omega,dn.trans nb⟩,by omega,?_⟩
    apply (Nat.le_div_iff_mul_le dp).mpr
    rw [mul_comm,eq]
    exact nb
  · rintro ⟨n,⟨d,k⟩⟩ hx ⟨m,⟨e,l⟩⟩ hy eq
    have de : d=e := congrArg Sigma.fst eq
    have kl : k=l := by cases eq;rfl
    simp only [Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisorsAntidiagonal] at hx hy
    have nm : n=m := by rw [←hx.2.1,←hy.2.1,de,kl]
    subst m;subst e;subst l;rfl
  · rintro ⟨d,k⟩ hy
    simp only [Finset.mem_sigma,Finset.mem_Icc] at hy
    have dp : 0<d := by omega
    have kp : 0<k := by omega
    have bound : d*k≤N := by simpa only [mul_comm] using (Nat.le_div_iff_mul_le dp).mp hy.2.2
    refine ⟨⟨d*k,⟨d,k⟩⟩,?_,rfl⟩
    simp only [Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨Nat.mul_pos dp kp,bound⟩,trivial,Nat.ne_of_gt (Nat.mul_pos dp kp)⟩
  · intros;rfl

/-- The sum of the first m odd positive integers, in the target real field. -/
theorem odd_sum (m : ℕ) : (∑k∈Icc 1 m,(2*(k:ℝ)-1))=(m:ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih]
    push_cast
    ring

/-- Möbius inversion at one positive integer, arranged for square cutoffs. -/
theorem moebius_odd (n : ℕ) (np : 0<n) :
    (∑p∈n.divisorsAntidiagonal,(μ p.1:ℝ)*(2*(p.2:ℝ)-1))=
      2*(Nat.totient n:ℝ)-(if n=1 then 1 else 0) := by
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f:=fun m=>2*(Nat.totient m:ℝ)-(if m=1 then 1 else 0))
    (g:=fun m=>2*(m:ℝ)-1)).mp ?_ n np
  intro m mp
  have phi : (∑d∈m.divisors,(Nat.totient d:ℝ))=(m:ℝ) := by exact_mod_cast Nat.sum_totient m
  have one : (∑d∈m.divisors,(if d=1 then (1:ℝ) else 0))=1 := by
    simp [Nat.one_mem_divisors.mpr (Nat.ne_of_gt mp)]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,phi,one]

/-- Literal square-floor identity displayed in the manuscript, with positive
natural cutoff n. For a real cutoff x, take n=floor(x). -/
theorem moebius_square_identity (n : ℕ) (np : 1≤n) :
    2*summatory n=1+∑d∈Icc 1 n,(μ d:ℝ)*((n/d:ℕ):ℝ)^2 := by
  have h := Finset.sum_congr (s₁:=Icc 1 n) rfl (fun m hm=>moebius_odd m (Finset.mem_Icc.mp hm).1)
  rw [divisor_hyperbola n (fun d k=>(μ d:ℝ)*(2*(k:ℝ)-1))] at h
  have left : (∑d∈Icc 1 n,∑k∈Icc 1 (n/d),(μ d:ℝ)*(2*(k:ℝ)-1))=
      ∑d∈Icc 1 n,(μ d:ℝ)*((n/d:ℕ):ℝ)^2 := by
    apply Finset.sum_congr rfl
    intro d _
    rw [←Finset.mul_sum,odd_sum]
  have one : (∑m∈Icc 1 n,(if m=1 then (1:ℝ) else 0))=1 := by simp [np]
  rw [left,Finset.sum_sub_distrib,←Finset.mul_sum,one] at h
  dsimp [summatory]
  linarith only [h]

theorem real_moebius_bounded (d : ℕ) : |(μ d:ℝ)|≤1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))

/-- Closed quantitative summatory estimate, with the standard Euler totient
and pi. Every hypothesis of the analytic bridge is discharged internally. -/
theorem summatory_error (n : ℕ) (np : 1≤n) :
    |summatory n-3/Real.pi^2*(n:ℝ)^2|≤(n:ℝ)*(2+Real.log n) :=
  summatory_quantitative_of_identity (fun d=>(μ d:ℝ)) real_moebius_bounded moebius_square_identity n np

end
end NoFourCircle.TotientQuantitative
