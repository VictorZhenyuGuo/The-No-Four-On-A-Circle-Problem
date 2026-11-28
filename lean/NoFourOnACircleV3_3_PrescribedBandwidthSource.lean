import NoFourOnACircleV3_3_HostThirdPaperTrials
import NoFourOnACircleV3_3_PrescribedBandwidthParameters

/-! # Actual two-layer populations for arbitrary prescribed bandwidth parameters

The source construction is the proved first matching restricted to the host
and the original second-layer sampler. Parameters are fixed before every
query. No finite-pattern or moment conclusion is assumed. -/
namespace NoFourCircle.PrescribedBandwidth
open FirstLineGraph FirstDirections FirstSource SecondGraph SecondGeometry
open PaperScale RootTestVariance RootTestGeometry RowConditional JointPattern.Grid PaperPattern
open BandwidthImplementation TwoColourPopulation HostPopulation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000
set_option maxHeartbeats 1200000

private theorem represent {n} (Q : List GridPoint) (on : ∀q∈Q,q∈squarePoints n) :
    ∃qs : List (Site n),qs.map label=Q := by
  let f (q : {x // x∈Q}) := ((board_label n q.val).mp (on q.val q.property)).choose
  refine ⟨Q.attach.map f,?_⟩
  have eq (q : {x // x∈Q}) : label (f q)=q.val := ((board_label n q.val).mp (on q.val q.property)).choose_spec
  simp only [List.map_map,show label ∘ f=Subtype.val from funext eq,List.attach_map_subtype_val]

private theorem prior_case {c n host} (E : HostPopulation.Construction c n host) (ml : 0≤E.μ) (au : E.α≤1)
    (I : List GridPoint) (nd : I.Nodup) (small : I.length≤R n) (ok : gridOK n (dirs (R n)) I=true) (inside : ∀ p ∈ I, p ∈ host) :
    ((|(n:ℚ)^I.length*E.prob I []-E.α^I.length|:ℚ):ℝ) ≤
      (n:ℝ)^(-(2/5):ℝ)*Real.exp (66*((I.length:ℝ)+1)*Real.log (((E.H:ℝ)+2)*((I.length:ℝ)+2))) := by
  have cap : I.length≤(B n)^10001 := by
    have r := E.window.rank
    have rp := E.window.positiveR
    have consume : R n ≤ (R n)^2 := by simpa [pow_two] using Nat.mul_le_mul_left (R n) rp
    exact (small.trans (by omega : R n≤B n)).trans (Nat.le_self_pow (by decide : 10001≠0) _)
  have src:=E.firstLaw I nd cap
  have hok : HostSource.hostOK host (gridOK n (dirs (R n))) I = true := by
    simp only [HostSource.hostOK,ok,Bool.true_and,List.all_eq_true,decide_eq_true_eq]
    exact inside
  rw [hok,if_pos rfl] at src
  have bound : |inclusion E.prior I-E.μ^I.length|≤εn n*E.μ^I.length := by
    change (1-εn n)*E.μ^I.length≤_ ∧ _≤(1+εn n)*E.μ^I.length at src
    rw [abs_le];constructor <;> linarith only [src.1,src.2]
  have prior : E.prob I []=inclusion E.prior I := by
    simpa [HostPopulation.Construction.prob,HostPopulation.Construction.population,occurs] using
      unconditional_empty E.window E.positive host E.prior E.H E.σ E.width E.minDegree E.maxDegree I
  have ap : 0≤E.α := mul_nonneg (Nat.cast_nonneg _) ml
  have eps : 0≤εn n := zpow_nonneg (Nat.cast_nonneg _) _
  have a : |(n:ℚ)^I.length*E.prob I []-E.α^I.length|≤εn n := by
    rw [prior]
    have eq : (n:ℚ)^I.length*inclusion E.prior I-E.α^I.length =
      (n:ℚ)^I.length*(inclusion E.prior I-E.μ^I.length) := by simp [HostPopulation.Construction.α,mul_pow,mul_sub]
    rw [eq,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    have norm:=mul_le_mul_of_nonneg_left bound (pow_nonneg (Nat.cast_nonneg n : (0:ℚ)≤n) I.length)
    have smallAlpha:=mul_le_mul_of_nonneg_left (pow_le_one₀ ap au (n:=I.length)) eps
    calc _ ≤ _ := norm
         _ = εn n*E.α^I.length := by dsimp [HostPopulation.Construction.α];rw [mul_pow];ring
         _ ≤ _ := smallAlpha.trans_eq (mul_one _)
  have nr : (1:ℝ)≤n := by exact_mod_cast E.positive
  have hp : (2:ℝ)<E.H := by exact_mod_cast E.width
  have b:=Real.rpow_le_rpow_of_exponent_le nr (by norm_num : (-(1/2):ℝ)≤ -(2/5))
  have l : 0≤Real.log (((E.H:ℝ)+2)*((I.length:ℝ)+2)) := Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α:=ℝ) I.length])
  have ex := Real.one_le_exp (show 0≤66*((I.length:ℝ)+1)*Real.log (((E.H:ℝ)+2)*((I.length:ℝ)+2)) by positivity)
  exact (((Rat.cast_le (K:=ℝ)).mpr a).trans E.window.relative_error).trans
    (b.trans (le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) ex))

/-- All source assumptions and scalar choices are realized simultaneously.
The conditional upper bound holds separately for each first-layer history. -/
theorem source : ∀ᶠ n : ℕ in Filter.atTop,
    ∀(X : ℝ)(P : Parameters n X)(host : Finset GridPoint),∃ E : HostPopulation.Construction P.c n host,
      (1-12*(n:ℝ)^(-(1/100000):ℝ)≤(E.α:ℝ) ∧ (E.α:ℝ)≤1-2*(n:ℝ)^(-(1/100000):ℝ)) ∧
      (1-16*(n:ℝ)^(-(1/100000):ℝ)≤(E.β:ℝ) ∧ (E.β:ℝ)≤1-2*(n:ℝ)^(-(1/100000):ℝ)) ∧
      (∀k, PaperCompatible n (R n) (E.population.outcome k).1.toFinset (E.population.outcome k).2.toFinset ∧
        (∀ p ∈ (E.population.outcome k).1, p ∈ host) ∧ (∀ p ∈ (E.population.outcome k).2, p ∈ host)) ∧
      (∀(old : Finset (Site n)) (Q : List (Site n)),Q.Nodup → Q.length≤R n →
        HostSecondSampler.actualProb E.window E.positive host old E.H E.σ E.width E.minDegree E.maxDegree Q≤2*(W E.H/n)^Q.length) ∧
      HostPopulation.PatternLaw E ∧ 0<E.μ := by
  have grow : ∀ᶠ n : ℕ in Filter.atTop,24≤(n:ℝ)^(1/100000:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : 0<(1/100000:ℝ))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 24
  filter_upwards [HostPaperPatternLaw.paper_pattern,first_source,eventually_window,Filter.eventually_ge_atTop (1:ℕ),grow]
    with n pattern first w hn big
  intro X P host
  let H:=P.H
  let σ:=P.σ
  have hp:=P.width
  have rh:=P.lower
  have hx : (H:ℝ)≤realWidth P.c n:=by simpa only [P.real_width] using P.upper
  have bands : ∀k≤n,CyclicProjection.halfBand k H=⌊(k:ℝ)/realWidth P.c n⌋₊:=by simpa only [P.real_width] using P.floors
  have sl:=P.slack_lower
  have su:=P.slack_upper
  have s1:=P.slack_one
  have dl:=P.minDegree
  have du:=P.maxDegree
  let μ:=paperIntensity n (NibbleSchedule.canonicalSlots (firstGraph n (R n)) (fun _=>1)) (theta (R n)) n
  obtain ⟨L,src,support,al,au⟩:=first
  let M := HostSource.restrictLaw host L
  have hsrc := HostSource.source_restrict host L _ _ _ _ src
  have hsupp : ∀ o ∈ M.outcomes, o.Nodup ∧ gridOK n (dirs (R n)) o = true ∧ ∀ p ∈ o, p ∈ host := by
    intro o ho
    refine ⟨HostSource.support_nodup ho, ?_, HostSource.support_in_host ho⟩
    obtain ⟨old, mem, rfl⟩ := HostSource.restrict_support ho
    exact HostSource.gridOK_mono (support old mem) (fun p hp => (HostSource.mem_restrictOutcome host old p).mp hp |>.1)
  let E : HostPopulation.Construction P.c n host := ⟨w,hn,M,μ,H,σ,hp,⟨rh,hx⟩,bands,⟨sl,su,s1⟩,dl,du,hsrc,hsupp⟩
  have pos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have s0 : 0≤σ := by exact_mod_cast (Real.rpow_nonneg pos.le (-(1/20):ℝ)).trans sl
  have gamma : (n:ℝ)^(-(1/100000):ℝ)≤1/24 := by
    rw [Real.rpow_neg pos.le];simpa only [one_div] using inv_anti₀ (by norm_num) big
  change 1-12*(n:ℝ)^(-(1/100000):ℝ)≤n*(μ:ℝ) at al
  change (n:ℝ)*(μ:ℝ)≤1-2*(n:ℝ)^(-(1/100000):ℝ) at au
  have ml : 0<μ := by
    have h : 0<(μ:ℝ) := pos_of_mul_pos_right (by linarith only [al,gamma] : 0<(n:ℝ)*μ) pos.le
    exact_mod_cast h
  have nm : (n:ℚ)*μ≤1 := by exact_mod_cast au.trans (sub_le_self 1 (by positivity))
  have aeq : (E.α:ℝ)=(n:ℝ)*(μ:ℝ) := by simp only [E,HostPopulation.Construction.α,Rat.cast_mul,Rat.cast_natCast]
  have beq : (E.β:ℝ)=(n:ℝ)*(secondScale n H σ:ℝ)/(W H:ℝ) := by simp only [E,HostPopulation.Construction.β,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]
  refine ⟨E,⟨aeq ▸ al,aeq ▸ au⟩,?_,(fun k => ⟨(joint_support w hn host M H σ hp dl du hsupp k).1,
    (joint_support w hn host M H σ hp dl du hsupp k).2.2.2⟩),?_,?_,ml⟩
  · exact ⟨beq ▸ beta_lower w hn H σ hp s0 su dl du,(beta_upper w hn H σ hp s0 dl du).2.2⟩
  · intro old Q nd len
    by_cases emp : Q=[]
    · subst Q
      rw [←HostSecondSampler.layer_event]
      change (HostSecondSampler.layer w hn host old H σ hp dl du).average (fun _=>1)≤2*(W H/n)^0
      simp [Population.average,Population.total]
    · have rpos:=w.positiveR
      have sq : R n≤(R n)^2 := by simpa [pow_two] using Nat.mul_le_mul_left (R n) rpos
      have rank:=w.rank
      exact HostSecondSampler.all_histories_upper w hn host old H σ hp s0 dl du Q nd emp
        ((len.trans (by omega : R n≤B n)).trans (Nat.le_self_pow (by decide : 10001≠0) _))
  · intro I Q ni nq dim
    by_cases h : PaperCompatible n (R n) I.toFinset Q.toFinset ∧
        (∀ p ∈ I, p ∈ host) ∧ (∀ p ∈ Q, p ∈ host)
    · rw [if_pos h]
      by_cases empty : Q=[]
      · subst Q
        simpa only [List.length_nil,Nat.add_zero,pow_zero,mul_one,show HostAverage.kernels n host E.H I []=1 from rfl]
          using prior_case E ml.le nm I ni (by omega) ((as_ok n _ I).mp h.1.2.1) h.2.1
      · obtain ⟨ys,rfl⟩:=represent Q (fun q hq=> List.mem_toFinset.mp (h.1.2.2.1.1 (List.mem_toFinset.mpr hq)))
        have ly : ys.length+I.length≤R n := by simpa [Nat.add_comm] using dim
        have dis (x) (hx : x∈ys.map label) : x∉I := fun ix=>Finset.disjoint_left.mp h.1.1 (List.mem_toFinset.mpr ix) (List.mem_toFinset.mpr hx)
        have q:=pattern w hn host L μ H σ hp ml nm s1 rh sl dl du src support I ys ni (List.Nodup.of_map label nq)
          (fun z=>empty (by simp [z])) ((as_ok n _ I).mp h.1.2.1) ((as_ok n _ _).mp h.1.2.2.1) h.2.1
          (fun q hq => h.2.2 _ (List.mem_map.mpr ⟨q,hq,rfl⟩)) dis (by omega) h.1.2.2.2
        simpa only [E,HostPopulation.Construction.prob,HostPopulation.Construction.population,HostPopulation.Construction.α,HostPopulation.Construction.β,List.length_map] using q
    · rw [if_neg h]
      exact incompatible_zero E I Q h
end
end NoFourCircle.PrescribedBandwidth
