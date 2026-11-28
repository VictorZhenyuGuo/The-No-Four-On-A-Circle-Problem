import NoFourOnACircleV3_2_ThirdCapacityError
import NoFourOnACircleV3_2_ThirdUnionMean
import NoFourOnACircleV3_2_ThirdErrorCosts
import NoFourOnACircleV3_2_ThirdMass
import NoFourOnACircleV3_2_GlobalThirdClip
import NoFourOnACircleV3_2_ThirdReferenceMass

namespace NoFourCircle.ThirdGraph
open FirstDirections FirstSource RootTestGeometry FirstLineGraph
open TwoColourPopulation PaperScale ThirdLayer.ThirdSpread ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open ThirdLayer.TwoAxisRoots ThirdLayer.FixedOrder ThirdLayer.MergedRootLines FractionalClipping Filter BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 900000

theorem old_size_rational {c n} (E : Construction c n)
    (oldBound : (n:ℝ)*(2-28*(n:ℝ)^(-(1/100000):ℝ))-(n:ℝ)*(realWidth c n)^(-20:ℝ)≤
      (E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ)):ℝ)) :
    (n:ℚ)*(2-29/(R n:ℚ))≤E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ)):=by
  have pays:=basic_costs E
  have rpos : (0:ℝ)<R n :=by exact_mod_cast E.window.positiveR
  have dc : (n:ℝ)^(-(1/100000):ℝ)≤1/(R n:ℝ):=by
    have natRB : R n≤B n:=by exact_mod_cast pays.2.2.1
    have rbound : (R n:ℝ)≤(n:ℝ)^(1/100000:ℝ):=(by exact_mod_cast natRB : (R n:ℝ)≤B n).trans E.window.lower
    rw [Real.rpow_neg (by positivity)];simpa only [one_div] using inv_anti₀ rpos rbound
  have tol : (realWidth c n)^(-20:ℝ)≤1/(R n:ℝ):=by
    apply (tolerance_bound E).trans
    simpa only [Rat.cast_one,Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr pays.2.2.2.2.1
  apply (Rat.cast_le (K:=ℝ)).mp;push_cast;apply le_trans _ oldBound
  have d:=mul_le_mul_of_nonneg_left dc (by positivity : (0:ℝ)≤n)
  have t:=mul_le_mul_of_nonneg_left tol (by positivity : (0:ℝ)≤n)
  simp only [div_eq_mul_inv] at d t ⊢
  linarith only [d,t]

theorem square_size : ∀ᶠ n : ℕ in atTop,∀{c : ℝ} (E : Construction c n) (w : MomentPaperWindow E)
    (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n)
    (_cmp : physicalComparison E) (_caps : LoadCaps E (2/n)) (_room : E.H^2600≤(n:ℚ))
    (_oldBound : (n:ℝ)*(2-28*(n:ℝ)^(-(1/100000):ℝ))-(n:ℝ)*(realWidth c n)^(-20:ℝ)≤
      (E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ)):ℝ)),
    (n:ℚ)*(5/2-12800/(R n:ℚ))≤(unionLaw E (actualLast E w ds)).average (fun Z=>(Z.card:ℚ)) := by
  filter_upwards [union_mean] with n mean
  intro c E w ds cmp caps room oldBound
  let X:=asExperiment E;let H:=E.H;let N:ℚ:=n;let r:ℚ:=R n;let f:=factor n E.σ
  let wt:=∑o∈X.atoms,X.law.mass o*total (activeBase E (X.first o) (X.second o)) (clippedAt E (X.first o) (X.second o))
  let old:=E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ))
  let q:=rejectionCost n H
  have base:=basic_costs E
  have r1:1≤r:=base.1;have rpos:0<r:=zero_lt_one.trans_le r1
  have rh:r≤H:=base.2.1;have hp:0<H:=rpos.trans_le rh
  have np:0<N:=by dsimp [N];exact_mod_cast (show 0<n from E.positive)
  have er:=bounded_costs E room
  have slack : 0≤E.σ:=by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/20):ℝ)).trans E.slack.1
  have ft:=factor_bounds E.window slack
  have f0 : 0≤f:=ft.1;have f1:f≤1:=ft.2
  have sr:=SpecialProjection.square_reference_mass E w.first w.second w.trial
  have gl:=global_clip E w cmp (2/n) (by positivity) caps room
  have tot:=clipped_total_lower E cmp (fun o=>clippedAt E (X.first o) (X.second o)) _ gl
  have ep : 2/N≤1/H^4:=by
    apply (div_le_div_iff₀ np (pow_pos hp 4)).mpr
    have H2:2≤H:=E.width.le
    calc
      _≤H*H^4:=mul_le_mul_of_nonneg_right H2 (pow_nonneg hp.le _)
      _=H^5:=by ring
      _≤H^2600:=pow_le_pow_right₀ (by linarith only [H2]) (by decide)
      _≤1*N:=by simpa using room
  have lp:1800*r^3*(2/N+rootError E)≤12600/r:=
    (mul_le_mul_of_nonneg_left (add_le_add ep (le_refl (rootError E))) (by positivity : 0≤1800*r^3)).trans er.2.1
  have d:43/(12*H)≤4/r:=by apply (div_le_div_iff₀ (by positivity) rpos).mpr;linarith only [rh,rpos]
  have kl : (1/2-12637/r)*N^2≤wt:=by
    have t:=(le_div_iff₀ (pow_pos np 2)).mp sr
    have b1:=mul_le_mul_of_nonneg_right d (pow_nonneg np.le 2)
    have b2:=mul_le_mul_of_nonneg_right er.1 (pow_nonneg np.le 2)
    have b3:=mul_le_mul_of_nonneg_right base.2.2.2.2.1 (pow_nonneg np.le 2)
    have b4:=mul_le_mul_of_nonneg_right lp (pow_nonneg np.le 2)
    change (∑p∈grid n,(model E).reference p .free)-N^2*tolerance E-1800*N^2*r^3*(2/N+rootError E)≤wt at tot
    change (1/2-43/(12*H)-32*H/N)*N^2≤_ at t
    simp only [div_eq_mul_inv] at t b1 b2 b3 b4 tot ⊢
    linarith only [t,b1,b2,b3,b4,tot]
  have priced : (1/2-12645/r)*N≤f*wt/N:=by
    apply (le_div_iff₀ np).mpr
    have step:=mul_le_mul_of_nonneg_left kl f0
    have fb:1-15/r≤f:=base.2.2.2.1
    have m:=mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity : (0:ℚ)≤12637/r) f1) (pow_nonneg np.le 2)
    have m2:=mul_le_mul_of_nonneg_right fb (pow_nonneg np.le 2)
    have m3:=mul_nonneg (by positivity : (0:ℚ)≤1/r) (pow_nonneg np.le 2)
    simp only [div_eq_mul_inv] at step m m2 m3 ⊢
    linarith only [step,m,m2,m3]
  have loss : N*weightBound H*(1/N+q)≤N*(2/r):=by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left er.2.2 np.le
  have gross:=mean E w ds
  change old+f*wt/N-N*weightBound H*(1/N+q)≤_ at gross
  have left:N*(2-29/r)≤old:=old_size_rational E oldBound
  have non:=mul_nonneg np.le (by positivity : (0:ℚ)≤1/r)
  change N*(5/2-12800/r)≤_
  simp only [div_eq_mul_inv] at gross priced loss left non ⊢
  linarith only [gross,priced,loss,left,non]

end
end NoFourCircle.ThirdGraph
