import NoFourOnACircleV3_3_HostFinitePattern
import NoFourOnACircleV3_2_ErrorEnvelope
import NoFourOnACircleV3_2_SecondIntensity
/-! # Uniform two-colour inclusion probabilities for an arbitrary host
All kernel ranks are recomputed on the host. The underlying population is the
actual restriction and host-dependent sampler, with no host-law assumption. -/
namespace NoFourCircle.HostPaperPatternLaw
open FirstLineGraph FirstDirections FirstSource SecondGraph SecondGeometry
open PaperScale RootTestVariance RootTestGeometry RowConditional JointPattern.Grid PaperPattern
open OldHistoryClipping PaperPattern.Rejection TwoColourPopulation
noncomputable section
set_option exponentiation.threshold 12000
set_option maxHeartbeats 500000

/-- Pinning is bounded without any lower bound on host-line occupancy. -/
theorem kernel_budget (n : ℕ) (host : Finset GridPoint) (I Q : List GridPoint) {H : ℚ} (h : 2 < H) :
    0 ≤ HostAverage.kernels n host H I Q ∧
    HostAverage.kernels n host H I Q ≤ ((1+H)^4)^Q.length := by
  classical
  let p := splitLines n I.toFinset (Q.flatMap rootLines)
  have l := (split_spec n I.toFinset (Q.flatMap rootLines)).1.length_eq
  simp only [List.length_append,List.length_map,root_lines_length] at l
  have a : p.1.length ≤ 4*Q.length := by dsimp [p]; omega
  obtain ⟨lo,hi⟩ := HostPattern.pin_bounds n host h p.1
  refine ⟨lo,hi.trans ?_⟩
  rw [←pow_mul]
  exact (pow_le_pow_left₀ (by linarith) (by linarith : H ≤ 1+H) _).trans
    (pow_le_pow_right₀ (by linarith) a)

private theorem nonnegative_geo (n : ℕ) (rs : Finset ResourcePair) (ax : Finset ProbeGraph.Axis) (I Q : Finset GridPoint) (μ : ℚ) (ml : 0≤μ) :
    0≤allowance n rs ax I Q μ := by unfold allowance;positivity

private theorem nonnegative_cost (j m c : ℕ) (e H μ : ℚ) (ep : 0≤e) (hp : 0≤H) (mp : 0≤μ) :
    0≤e+(4*j:ℕ)*((3*(c*(m+1+1):ℕ):ℚ)+1)*H*μ := by positivity

theorem paper_pattern : ∀ᶠ n : ℕ in Filter.atTop, ∀(w : Window n) (hn : 1≤n) (host : Finset GridPoint) (L : Law) (μ H σ : ℚ)
    (hp : 2<H) (_ml : 0<μ) (_nm : (n:ℚ)*μ≤1) (_s1 : σ≤1) (_rH : (R n:ℝ)≤(H:ℝ))
    (_sl : (n:ℝ)^(-(1/20):ℝ)≤(σ:ℝ)) (dl : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (du : (D₂ n H σ:ℝ)≤2*n),
    SourceLaw L (gridOK n (dirs (R n))) μ (εn n) ((B n)^10001) →
    (∀o∈L.outcomes,gridOK n (dirs (R n)) o=true) →
    ∀(I : List GridPoint) (Q : List (Site n)), I.Nodup → Q.Nodup → Q≠[] →
    gridOK n (dirs (R n)) I=true → gridOK n (dirs (R n)) (Q.map label)=true →
    (∀ p ∈ I, p ∈ host) → (∀ q ∈ Q, label q ∈ host) →
    (∀p∈Q.map label,p∉I) → I.length+Q.length≤R n →
    distinctChords n (directions (R n)) I.toFinset (Q.map label).toFinset →
    let M:=HostSource.restrictLaw host L
    let Y:=Q.map label
    let α:=(n:ℚ)*μ
    let β:=(n:ℚ)*secondScale n H σ/W H
    let t:=I.length+Q.length
    let obs:=(HostPopulation.joint w hn host M H σ hp dl du).average (fun o=>occurs I o.1*occurs Y o.2)
    ((|(n:ℚ)^t*obs-α^I.length*β^Q.length*HostAverage.kernels n host H I Y|:ℚ):ℝ) ≤
      (n:ℝ)^(-(2/5):ℝ)*Real.exp (66*((t:ℝ)+1)*Real.log (((H:ℝ)+2)*((t:ℝ)+2))) := by
  filter_upwards [HostFinitePattern.finite_pattern] with n jointBound
  intro w hn host L μ H σ hp ml nm s1 rH sl dl du src legal I Q ni nq ne okI okQ iHost qHost dis dim distinct
  let M:=HostSource.restrictLaw host L
  let r:=R n
  let Y:=Q.map label
  let ds:=dirs r
  let ε:=εn n
  let S:=secondScale n H σ
  let κ:=clippingCost n r Q.length I.length H ε (gapAt n σ)
  let g:=allowance n (Pools.resources ds.toFinset r n) (Pools.axes ds.toFinset r n) I.toFinset Y.toFinset μ
  let loss:=1/(n:ℚ)+(κ+g/inclusion M I)
  let a:=ε+(4*Q.length:ℕ)*((3*(capAt n*(ds.toFinset.card+1+1):ℕ):ℚ)+1)*H*μ
  have ed : 0≤ε := zpow_nonneg (Nat.cast_nonneg _) _
  have Bbig : (2:ℚ)≤B n := by exact_mod_cast w.base
  have ehalf : ε≤1/2 := by
    have z : ε≤(B n:ℚ)^(-1:ℤ) := zpow_le_zpow_right₀ (by linarith only [Bbig]) (by decide)
    rw [zpow_neg_one] at z
    exact z.trans (by simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℚ)<2) Bbig)
  have rB : R n≤B n := by
    have z:=w.rank
    have q:=(show R n≤(R n)^2 by simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left (R n) w.positiveR)
    omega
  have ub : I.length≤(B n)^10001 := (show I.length≤B n by omega).trans
    (Nat.le_self_pow (by decide : 10001≠0) _)
  have q := src I ni ub
  rw [okI,if_pos rfl] at q
  rw [← HostSource.inclusion_restrict_of_subset host L I iHost] at q
  change (1-ε)*μ^I.length ≤ inclusion M I ∧ inclusion M I≤(1+ε)*μ^I.length at q
  have d : 0≤μ^I.length := pow_nonneg ml.le _
  have pr : μ^I.length≤2*inclusion M I := by
    have zz:=mul_le_mul_of_nonneg_right ehalf d
    linarith only [q.1,zz]
  have pr2 : inclusion M I≤2*μ^I.length := q.2.trans (mul_le_mul_of_nonneg_right (by linarith only [ehalf]) d)
  have pp : 0 < inclusion M I := by have :=pow_pos ml I.length;linarith only [this,pr]
  have hh : 0≤H := by linarith only [hp]
  have kp : 0≤κ := by dsimp [κ,clippingCost,varianceBudget];positivity
  have gp : 0≤g := nonnegative_geo _ _ _ _ _ _ ml.le
  have lp : 0≤loss := by dsimp [loss];positivity
  have pos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have sp : 0≤σ := by exact_mod_cast (Real.rpow_nonneg pos.le (-(1/20):ℝ)).trans sl
  have upper := beta_upper w hn H σ hp sp dl du
  have beta : (n:ℚ)*S/W H≤1 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    have z:=upper.2.2
    rw [Rat.cast_one]
    exact z.trans (by linarith only [Real.rpow_nonneg pos.le (-(1/100000):ℝ)])
  have prob:=jointBound w hn host L μ H σ hp ml nm s1 sl dl du src legal I Q ni nq ne okI okQ iHost qHost dis dim distinct
  let J:=(HostPopulation.joint w hn host M H σ hp dl du).average (fun o=>occurs I o.1*occurs Y o.2)
  have ny:=nq.map (@label_inj n)
  have wk : HostAverage.kernels n host H I Y≤(W H)^Q.length := by simpa only [Y,List.length_map,W] using (kernel_budget n host I Y hp).2
  have eb : error n (capAt n) ds I Y μ H ε≤μ^I.length*(W H)^Q.length*a := by
    simpa only [a,Y,List.length_map,W] using error_budget n (capAt n) ds I Y μ H ε hp ml.le ed
  have wp : 0<W H := pow_pos (by linarith only [hp]) _
  have ar : 0≤a := nonnegative_cost _ _ _ _ _ _ ed hh ml.le
  have rr := normalize (n:=(n:ℚ)) (i:=I.length) (q:=Q.length) (J:=J) (a:=a) (e:=ε) (W:=W H) (S:=S)
    (μ:=μ) (loss:=loss) (K:=HostAverage.kernels n host H I Y) (prior:=inclusion M I) (err:=error n (capAt n) ds I Y μ H ε) (Nat.cast_nonneg _) ml.le upper.1 wp ar ⟨ed,by linarith only [ehalf]⟩ lp nm beta pr2 wk eb rfl prob
  have fin:=error_envelope w hn I Y ni ny μ ε H σ (inclusion M I) ml nm hp rH ed w.relative_error sl pr
    (by simpa only [Y,List.length_map] using dim)
  exact ((Rat.cast_le (K:=ℝ)).mpr rr).trans (by simpa only [Y,List.length_map,ε,r,ds,a,loss,κ,g,capAt] using fin)

end
end NoFourCircle.HostPaperPatternLaw
