import NoFourOnACircleV3_2_JointPopulation
import NoFourOnACircleV3_2_SamplerScalars

/-! # The finite two-layer law of Section 3 on one genuine sampling space -/
namespace NoFourCircle.TwoColourPopulation
open FirstLineGraph FirstDirections FirstSource SecondGraph SecondGeometry FiniteTypedHypergraph
open PaperScale RootTestVariance RootTestGeometry RowConditional JointPattern.Grid PaperPattern PaperPattern.Rejection
open OldHistoryClipping

noncomputable section

theorem unconditional_empty {n : ℕ} (w : Window n) (hn : 1≤n) (L : Law) (H σ : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n) (I : List GridPoint) :
    (joint w hn L H σ hp lo hi).average (fun o=>occurs I o.1) = inclusion L I := by
  have avg {α} (P : Population α) (c : ℚ) : P.average (fun _=>c)=c := by
    unfold Population.average;rw [←Finset.sum_mul,P.total,one_mul]
  simp only [joint,bind_average,push_average,avg,prior_average,inclusion]

abbrev εn (n : ℕ) := NibbleScale.scale (B n) (-51000)
def capAt (n : ℕ) := 5*R n+100

set_option exponentiation.threshold 12000 in
/-- The full finite pattern bound. The first-law hypothesis is supplied by
FirstSource.first_source. All geometric and clipping tests on its right-hand
side are the actual runtime tests. -/
theorem finite_pattern : ∀ᶠ n : ℕ in Filter.atTop, ∀(w : Window n) (hn : 1≤n) (L : Law) (μ H σ : ℚ)
    (hp : 2<H) (_ml : 0<μ) (_nm : (n:ℚ)*μ≤1) (_s1 : σ≤1)
    (_sl : (n:ℝ)^(-(1/20):ℝ)≤(σ:ℝ)) (dl : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (du : (D₂ n H σ:ℝ)≤2*n),
    SourceLaw L (gridOK n (dirs (R n))) μ (εn n) ((B n)^10001) →
    (∀o∈L.outcomes,gridOK n (dirs (R n)) o=true) →
    ∀(I : List GridPoint) (Q : List (Site n)), I.Nodup → Q.Nodup → Q≠[] →
    gridOK n (dirs (R n)) I=true → gridOK n (dirs (R n)) (Q.map label)=true →
    (∀p∈Q.map label,p∉I) → I.length+Q.length≤R n →
    distinctChords n (directions (R n)) I.toFinset (Q.map label).toFinset →
    let Y:=Q.map label
    let S:=secondScale n H σ
    let T:=μ^I.length*kernels n H I Y
    let k:=clippingCost n (R n) Q.length I.length H (εn n) (gapAt n σ)
    let res:=Pools.resources (directions (R n)) (R n) n
    let axes:=Pools.axes (directions (R n)) (R n) n
    let δ:=k + allowance n res axes I.toFinset Y.toFinset μ/inclusion L I
    let obs:=(joint w hn L H σ hp dl du).average (fun o=>occurs I o.1*occurs Y o.2)
    |obs-(S/W H)^Q.length*T| ≤
      S^Q.length*((1+εn n)*(error n (capAt n) (dirs (R n)) I Y μ H (εn n)/(W H)^Q.length)+
        εn n*(T/(W H)^Q.length)+inclusion L I*(1/(n:ℚ)+δ)) := by
  classical
  filter_upwards [full_pattern_from_checks,thinning_reciprocal,center_gap] with n pattern tail center
  intro w hn L μ H σ hp ml nm s1 sl dl du src legal I Q nd qd nonempty okI okQ dis dim separate
  let r:=R n
  let ds:=dirs r
  let Y:=Q.map label
  let c:=capAt n
  let k:=clippingCost n r Q.length I.length H (εn n) (gapAt n σ)
  have base : (1:ℚ)<B n := by exact_mod_cast (show 1<B n by have := w.base;omega)
  have ep0 : 0≤εn n := zpow_nonneg (Nat.cast_nonneg _) _
  have ep1 : 2*(εn n)≤1 := by
    have two : (2:ℚ)≤B n := by exact_mod_cast w.base
    have ee : εn n≤(B n:ℚ)^(-1:ℤ) := zpow_le_zpow_right₀ base.le (by decide)
    rw [zpow_neg_one] at ee
    have invs : (B n:ℚ)⁻¹≤(2:ℚ)⁻¹ := inv_anti₀ (by norm_num) two
    linarith
  have ep : εn n≤1 :=by linarith
  have ep' : εn n<1 :=by linarith
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have sp : 0<σ := by exact_mod_cast (Real.rpow_pos_of_pos npos (-(1/20:ℝ))).trans_le sl
  have scalars:=sampler_scalars w hn H μ σ hp sp s1 ml.le nm dl (center H σ hp s1 sl dl)
  obtain ⟨mu1,mh,_,gp,dummy,slack⟩:=scalars
  have many : c≤(B n)^10001 := by
    have rpos:=w.positiveR
    have rank:=w.rank
    have bb : 2≤B n := w.base
    have cav : c≤(B n)^2 := by
      change 5*R n+100≤(B n)^2
      have sq : R n≤(R n)^2 := by simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left (R n) rpos
      have double : 2*B n≤(B n)^2 := by simpa only [pow_two] using Nat.mul_le_mul_right (B n) bb
      omega
    exact cav.trans (Nat.pow_le_pow_right (n:=B n) (i:=2) (j:=10001) (by omega) (by decide))
  have shrink : SourceLaw L (gridOK n ds) μ (εn n) c := fun A nd len=>src A nd (len.trans many)
  have ilen : I.length≤c:=by dsimp [c,capAt];omega
  have srcI:=shrink I nd ilen
  rw [okI,if_pos rfl] at srcI
  have prior : 0 < inclusion L I := (mul_pos (sub_pos.mpr ep') (pow_pos ml _)).trans_le srcI.1
  have clip:=actual_clipping_probability w hn L I Q H μ (εn n) σ (gapAt n σ) c hp ⟨ml.le,mu1⟩ ⟨ep0,ep1⟩
    nm mh gp nd (by dsimp [c,capAt];omega) prior legal shrink dummy slack
  have qcap : Q.length≤(B n)^10001 := (show Q.length≤c by dsimp [c,capAt];omega).trans many
  have checks:=actual_checks w hn L I Q H σ (1/n) k hp dl du legal qd nonempty qcap okQ prior
    (fun o _=>tail (oldSites n o) H σ hp sp.le s1 sl dl) clip
  have non : 0≤secondScale n H σ :=
    (actual_intensity w ∅ _ (code_monotone hn _ (empty_code hn)) dl du).1
  have free_len (ps : List GridPoint) : (ps.flatMap rootLines).length=4*ps.length := by
    simp [rootLines,Nat.mul_comm]
  have h := pattern c ds L μ H (W H) (secondScale n H σ) (εn n) (εn n) (1/n) k dirs_nonzero
    (dirs_special w.positiveR) ml.le hp (pow_le_pow_left₀ (by linarith) (by linarith) _) non ⟨ep0,ep⟩ ⟨ep0,ep⟩
    (by positivity) (by dsimp [k,clippingCost,varianceBudget];have e:=ep0;positivity)
    nm mh shrink legal I Y nd (qd.map label_inj) okI okQ dis
    (by rw [free_len];dsimp [c,capAt,Y];simp only [List.length_map];omega) (by dsimp [c,capAt];omega)
    (by change I.length≤R n;omega) prior _ _ _ _ (Pools.admissible _ _ _ (fun _ h=>nz_dir h))
    (pinned_exclusion ((as_ok n ds Y).mpr okQ).1 separate) checks
  dsimp only at h ⊢
  rw [joint_event]
  simpa only [Y,List.length_map] using h
end
end NoFourCircle.TwoColourPopulation
