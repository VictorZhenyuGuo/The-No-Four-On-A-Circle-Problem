import NoFourOnACircleV3_3_HostThirdRates
import NoFourOnACircleV3_3_HostThirdMass
import NoFourOnACircleV3_3_HostOldMass

/-! # A uniform pre-deletion size bound for the actual host sampler -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.FixedOrder ThirdLayer.PopulationTransfer ThirdLayer.HostMergedRootLines
open FirstSource FirstDirections FirstLineGraph SecondGraph RootTestGeometry RootTestVariance
open PaperScale JointPattern.Grid ThirdGraph TwoColourPopulation FractionalClipping Filter
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 900000

def thirdMean {c n host} (E : HostPopulation.Construction c n host) (w : LoadWindow (HostTransfer.modelData E))
    (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n) : ℚ :=
  ∑j∈HostTransfer.atoms E,E.population.mass j*((physical E w ds j).layer E.window E.positive).average (fun ys=>(ys.length:ℚ))

theorem third_size : ∀ᶠ n : ℕ in atTop,∀{c : ℝ} (host : Finset GridPoint) (E : HostPopulation.Construction c n host)
    (w : LoadWindow (HostTransfer.modelData E))
    (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n)
    (_cmp : physicalComparison E) (_wide : (100:ℚ)≤E.H) (_room : E.H^2600≤(n:ℚ)) (_seventh : E.H^7≤(B n:ℚ)),
    let D:=HostTransfer.modelData E
    (n:ℚ)*(D.prefactor*D.density-20/E.H-28900/E.H^7)≤thirdMean E w ds := by
  filter_upwards [union_mean] with n mean
  intro c host E w ds cmp wide room seventh D
  let H:=E.H
  let N:ℚ:=n
  let r:ℚ:=R n
  let f:=ThirdGraph.factor n E.σ
  let core:=D.prefactor*D.density
  let wt:=∑o∈HostTransfer.atoms E,E.population.mass o*total (D.graphBase (HostTransfer.first E o) (HostTransfer.second E o))
    (clippedAt E (HostTransfer.first E o) (HostTransfer.second E o))
  let old:=E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ))
  let q:=rejectionCost n H
  have h1 : 1≤H:=by dsimp only [H];linarith only [E.width]
  have hp:=zero_lt_one.trans_le h1
  have np:0<N:=by dsimp [N];exact_mod_cast (show 0<n from E.positive)
  have slack : 0≤E.σ:=by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/20):ℝ)).trans E.slack.1
  have ft:=factor_bounds E.window slack
  have f0 : 0≤f:=ft.1
  have f1 : f≤1:=ft.2
  have rho:=density_bounds D
  have core0 : 0≤core:=mul_nonneg w.prefactor.1 rho.1
  have core1 : core≤1:=(mul_le_mul w.prefactor.2 rho.2 rho.1 zero_le_one).trans_eq (one_mul 1)
  have sr:=reference_mass_sites D w
  have gl:=global_clip E w wide cmp (4/n) (by positivity) (load_caps D w) room
  have tot:=clipped_total_lower E w cmp (fun o=>clippedAt E (HostTransfer.first E o) (HostTransfer.second E o)) _ gl
  have rates:=fine_raw_costs E room
  have er : momentTolerance E≤1/H^7:=one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_right₀ h1 (by decide))
  have kl : (core-20/H-28834/H^7)*N^2≤wt := by
    have t:=(le_div_iff₀ (pow_pos np 2)).mp sr
    have b1:=mul_le_mul_of_nonneg_right rates.1 (pow_nonneg np.le 2)
    have b2:=mul_le_mul_of_nonneg_right er (pow_nonneg np.le 2)
    have b3:=mul_le_mul_of_nonneg_right rates.2.1 (pow_nonneg np.le 2)
    change (∑p∈D.sites.toFinset,D.reference p .free)-2*N^2*momentTolerance E-1800*N^2*r^3*(4/N+rootError E)≤wt at tot
    change (core-20/H-32*H/N)*N^2≤_ at t
    change 32*H/N*N^2≤32/H^7*N^2 at b1
    change 1800*r^3*(4/N+rootError E)*N^2≤28800/H^7*N^2 at b3
    simp only [div_eq_mul_inv] at t b1 b2 b3 tot ⊢
    linarith only [t,b1,b2,b3,tot]
  have priced : (core-20/H-28849/H^7)*N≤f*wt/N := by
    apply (le_div_iff₀ np).mpr
    have step:=mul_le_mul_of_nonneg_left kl f0
    have m:=mul_le_of_le_one_left (by positivity : (0:ℚ)≤20/H+28834/H^7) f1
    have m2:=mul_le_mul_of_nonneg_right (fine_sampling_factor E seventh) core0
    have m3:=mul_le_mul_of_nonneg_left core1 (show (0:ℚ)≤15/H^7 by positivity)
    have coefficient : core-20/H-28849/H^7≤f*(core-20/H-28834/H^7) := by
      simp only [div_eq_mul_inv] at m m2 m3 ⊢
      nlinarith only [m,m2,m3]
    have mul:=mul_le_mul_of_nonneg_right coefficient (sq_nonneg N)
    nlinarith only [mul,step]
  have loss : N*weightBound H*(1/N+q)≤N*(2/H^7) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left rates.2.2 np.le
  have gross:=mean host E w ds
  rw [actual_union_size] at gross
  change old+f*wt/N-N*weightBound H*(1/N+q)≤old+thirdMean E w ds at gross
  have non:=mul_nonneg np.le (by positivity : (0:ℚ)≤1/H^7)
  change N*(core-20/H-28900/H^7)≤_
  simp only [div_eq_mul_inv] at gross priced loss non ⊢
  linarith only [gross,priced,loss,non]

theorem union_size_from_old {c n host} (E : HostPopulation.Construction c n host)
    (w : LoadWindow (HostTransfer.modelData E))
    (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n)
    (third : (n:ℚ)*((HostTransfer.modelData E).prefactor*(HostTransfer.modelData E).density-20/E.H-28900/E.H^7)≤thirdMean E w ds)
    (old : 2*(HostTransfer.modelData E).density*(n:ℚ)-30*(n:ℚ)/E.H≤
      E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ))) :
    let ρ:=(HostTransfer.modelData E).density
    min (3*ρ) (1+3*ρ/2)*(n:ℚ)-30000*(n:ℚ)/E.H≤
      (unionLaw E (actualLast E w ds)).average (fun Z=>(Z.card:ℚ)) := by
  intro ρ
  have hp : 0<E.H:=by linarith only [E.width]
  have one : 1≤E.H:=by linarith only [E.width]
  have loss : 1/E.H^7≤1/E.H := one_div_le_one_div_of_le hp (le_self_pow₀ one (by decide : 7≠0))
  have scaled:=mul_le_mul_of_nonneg_left loss (show (0:ℚ)≤28900*n by positivity)
  have identity:=(prefactor_and_mass (HostTransfer.modelData E) w.density (density_bounds _).2).2.2
  rw [actual_union_size]
  change _≤_+thirdMean E w ds
  change (2+(HostTransfer.modelData E).prefactor)*ρ=min (3*ρ) (1+3*ρ/2) at identity
  rw [←identity]
  have pos : 0≤(n:ℚ)/E.H:=div_nonneg (Nat.cast_nonneg _) hp.le
  simp only [div_eq_mul_inv] at old third scaled pos ⊢
  nlinarith only [old,third,scaled,pos]

end
end NoFourCircle.HostThird
