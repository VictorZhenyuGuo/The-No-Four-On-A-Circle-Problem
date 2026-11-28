import NoFourOnACircleV3_2_FineThirdRates
import NoFourOnACircleV3_2_ThreeLayerTheorem

/-! # Three-layer size before deletion, including the first bandwidth correction -/
namespace NoFourCircle.ThirdGraph
open FirstDirections FirstSource RootTestGeometry FirstLineGraph
open TwoColourPopulation PaperScale ThirdLayer.ThirdSpread ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open ThirdLayer.TwoAxisRoots ThirdLayer.FixedOrder ThirdLayer.MergedRootLines FractionalClipping Filter BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 750000

theorem old_size_seventh {c n} (E : Construction c n) (room : E.H^7≤(B n:ℚ))
    (oldBound : (n:ℝ)*(2-28*(n:ℝ)^(-(1/100000):ℝ))-(n:ℝ)*(realWidth c n)^(-20:ℝ)≤
      (E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ)):ℝ)) :
    (n:ℚ)*(2-29/E.H^7)≤E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ)):=by
  have h1 : 1≤E.H:=by linarith only [E.width]
  have hp:=zero_lt_one.trans_le h1
  have Hpos:(0:ℝ)<(E.H:ℝ)^7:=by exact_mod_cast pow_pos hp 7
  have room' : (E.H:ℝ)^7≤(B n:ℝ):=by exact_mod_cast room
  have dc : (n:ℝ)^(-(1/100000):ℝ)≤1/(E.H:ℝ)^7:=by
    rw [Real.rpow_neg (Nat.cast_nonneg _)];exact (inv_anti₀ Hpos (room'.trans E.window.lower)).trans_eq (one_div _).symm
  have small : tolerance E≤1/E.H^7:=one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_right₀ h1 (by decide))
  have tol : (realWidth c n)^(-20:ℝ)≤1/(E.H:ℝ)^7:=by apply (tolerance_bound E).trans;exact_mod_cast small
  apply (Rat.cast_le (K:=ℝ)).mp;push_cast;apply le_trans _ oldBound
  have d:=mul_le_mul_of_nonneg_left dc (Nat.cast_nonneg n)
  have t:=mul_le_mul_of_nonneg_left tol (Nat.cast_nonneg n)
  simp only [div_eq_mul_inv] at d t ⊢;linarith only [d,t]

def thirdMean {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n) :=
  let X:=asExperiment E
  ∑j∈X.atoms,X.law.mass j*((physical E w ds j).layer E.window E.positive).average (fun ys=>(ys.length:ℚ))

theorem fine_third_size : ∀ᶠ n : ℕ in atTop,∀{c : ℝ} (E : Construction c n) (w : MomentPaperWindow E)
    (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n)
    (_cmp : physicalComparison E) (_caps : LoadCaps E (2/n)) (_room : E.H^2600≤(n:ℚ)) (_seventh : E.H^7≤(B n:ℚ)),
    (n:ℚ)*(1/2-43/(12*E.H)-14450/E.H^7)≤thirdMean E w ds:=by
  filter_upwards [union_mean] with n mean
  intro c E w ds cmp caps room seventh
  let X:=asExperiment E;let H:=E.H;let N:ℚ:=n;let r:ℚ:=R n;let f:=factor n E.σ
  let wt:=∑o∈X.atoms,X.law.mass o*total (activeBase E (X.first o) (X.second o)) (clippedAt E (X.first o) (X.second o))
  let old:=E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ))
  let q:=rejectionCost n H
  have h1 : 1≤H:=by dsimp only [H];linarith only [E.width]
  have hp:=zero_lt_one.trans_le h1
  have np:0<N:=by dsimp [N];exact_mod_cast (show 0<n from E.positive)
  have slack : 0≤E.σ:=by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/20):ℝ)).trans E.slack.1
  have ft:=factor_bounds E.window slack
  have f0 : 0≤f:=ft.1;have f1:f≤1:=ft.2
  have sr:=SpecialProjection.square_reference_mass E w.first w.second w.trial
  have gl:=global_clip E w cmp (2/n) (by positivity) caps room
  have tot:=clipped_total_lower E cmp (fun o=>clippedAt E (X.first o) (X.second o)) _ gl
  have rates:=fine_raw_costs E room
  have er : tolerance E≤1/H^7:=one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_right₀ h1 (by decide))
  have kl : (1/2-43/(12*H)-14433/H^7)*N^2≤wt:=by
    have t:=(le_div_iff₀ (pow_pos np 2)).mp sr
    have b1:=mul_le_mul_of_nonneg_right rates.1 (pow_nonneg np.le 2)
    have b2:=mul_le_mul_of_nonneg_right er (pow_nonneg np.le 2)
    have b3:=mul_le_mul_of_nonneg_right rates.2.1 (pow_nonneg np.le 2)
    change (∑p∈grid n,(model E).reference p .free)-N^2*tolerance E-1800*N^2*r^3*(2/N+rootError E)≤wt at tot
    change (1/2-43/(12*H)-32*H/N)*N^2≤_ at t
    change 32*H/N*N^2≤32/H^7*N^2 at b1
    change 1800*r^3*(2/N+rootError E)*N^2≤14400/H^7*N^2 at b3
    simp only [div_eq_mul_inv] at t b1 b2 b3 tot ⊢
    linarith only [t,b1,b2,b3,tot]
  have priced : (1/2-43/(12*H)-14441/H^7)*N≤f*wt/N:=by
    apply (le_div_iff₀ np).mpr
    have step:=mul_le_mul_of_nonneg_left kl f0
    have m:=mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity : (0:ℚ)≤43/(12*H)+14433/H^7) f1) (pow_nonneg np.le 2)
    have m2:=mul_le_mul_of_nonneg_right (fine_sampling_factor E seventh) (pow_nonneg np.le 2)
    change (1-15/H^7)*N^2≤f*N^2 at m2
    have m3:=mul_nonneg (by positivity : (0:ℚ)≤1/H^7) (pow_nonneg np.le 2)
    simp only [div_eq_mul_inv] at step m m2 m3 ⊢;linarith only [step,m,m2,m3]
  have loss : N*weightBound H*(1/N+q)≤N*(2/H^7):=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left rates.2.2 np.le
  have gross:=mean E w ds
  rw [actual_union_size] at gross
  change old+f*wt/N-N*weightBound H*(1/N+q)≤old+thirdMean E w ds at gross
  have non:=mul_nonneg np.le (by positivity : (0:ℚ)≤1/H^7)
  change N*(1/2-43/(12*H)-14450/H^7)≤_
  simp only [div_eq_mul_inv] at gross priced loss non ⊢;linarith only [gross,priced,loss,non]

/-- Both first-order size estimates hold in the same physical population. -/
theorem paper_predeletion_size : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,∃(E : Construction c n) (w : MomentPaperWindow E)
    (ds : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n),
    NearUnit E ∧ PatternLaw E ∧ physicalComparison E ∧ LoadCaps E (2/n) ∧ ConditionalSpread E (actualLast E w ds) ∧
    (n:ℚ)*(1/2-43/(12*E.H)-14450/E.H^7)≤thirdMean E w ds ∧
    (n:ℚ)*(5/2-43/(12*E.H)-14500/E.H^7)≤(unionLaw E (actualLast E w ds)).average (fun Z=>(Z.card:ℚ)):=by
  obtain ⟨c,cp,data⟩:=paper_model_moments
  refine ⟨c,cp,?_⟩
  filter_upwards [data,degree_scales cp,paper_power_room cp,bandwidth_seventh cp,fine_third_size] with n dat ds room seventh fine
  obtain ⟨E,near,law,w,_,cmp,old⟩:=dat
  have degrees:=ds E
  have caps:=square_load_caps E w
  have s3:=fine E w degrees cmp caps (room E w.width) (seventh E)
  refine ⟨E,w,degrees,near,law,cmp,caps,actual_spread E w degrees,s3,?_⟩
  rw [actual_union_size]
  have old2:=old_size_seventh E (seventh E) old
  change _≤_+thirdMean E w degrees
  have non:=mul_nonneg (Nat.cast_nonneg n : (0:ℚ)≤n) (by positivity [E.width] : (0:ℚ)≤1/E.H^7)
  simp only [div_eq_mul_inv] at old2 s3 non ⊢;linarith only [old2,s3,non]

end
end NoFourCircle.ThirdGraph
