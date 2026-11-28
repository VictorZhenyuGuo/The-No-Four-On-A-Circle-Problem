import NoFourOnACircleV3_3_PrescribedBandwidthWindows
import NoFourOnACircleV3_3_PrescribedBandwidthAsymptotics

/-! One actual source at every prescribed real bandwidth, before all moment queries. -/
namespace NoFourCircle.PrescribedBandwidth
open Filter FirstSource FirstDirections PaperScale BandwidthImplementation
open ThirdLayer.HostGenericTransfer
noncomputable section
set_option maxHeartbeats 1000000

/-- Floor preservation controls reciprocal bandwidth without any fixed-c limit. -/
theorem implemented_reciprocal {c n host} (E : HostPopulation.Construction c n host) :
    1/(E.H:ℝ)≤1/realWidth c n+1/(n:ℝ) := by
  let X:=realWidth c n
  let j:=⌊(n:ℝ)/X⌋₊
  have nn : (0:ℝ)<n:=by exact_mod_cast E.positive
  have qp : (0:ℝ)<E.H:=by exact_mod_cast (show 0<E.H by linarith only [E.width])
  have xp : 0<X:=Real.exp_pos _
  have fl:=E.floors n le_rfl
  change ((n:ℚ)/E.H).floor.toNat=j at fl
  have step : ((n:ℚ)/E.H).floor<(j:ℤ)+1:=by omega
  have bound:=Rat.floor_lt_iff.mp step
  have br : (n:ℝ)/E.H<(j:ℝ)+1:=by exact_mod_cast bound
  have jl : (j:ℝ)≤(n:ℝ)/X:=Nat.floor_le (div_nonneg nn.le xp.le)
  change 1/(E.H:ℝ)≤1/X+1/(n:ℝ)
  apply (le_of_mul_le_mul_right (a:=(n:ℝ)) ?_ nn)
  calc
    _=(n:ℝ)/E.H:=by ring
    _≤(n:ℝ)/X+1:=by linarith only [br,jl]
    _=_:=by field_simp

/-- In the finite subpolynomial window the implementation is within a factor2,
and every geometric kernel uses the exact prescribed half-band floor. -/
theorem implemented_bounds {c n host} (E : HostPopulation.Construction c n host)
    {X : ℝ} (eq : realWidth c n=X) (small : X≤n) :
    X/2≤(E.H:ℝ) ∧ (E.H:ℝ)≤X ∧
      ∀N≤n,CyclicProjection.halfBand N E.H=⌊(N:ℝ)/X⌋₊ := by
  have xp : 0<X:=eq ▸ Real.exp_pos _
  have qp : (0:ℝ)<E.H:=by exact_mod_cast (show 0<E.H by linarith only [E.width])
  have recp:=implemented_reciprocal E
  rw [eq] at recp
  have tail:=one_div_le_one_div_of_le xp small
  have inv : 1/(E.H:ℝ)≤2/X:=by
    simp only [div_eq_mul_inv,one_mul] at recp tail ⊢
    linarith only [recp,tail]
  have scaled:=(div_le_div_iff₀ qp xp).mp inv
  exact ⟨by linarith only [scaled],eq ▸ E.bandwidth.2,by simpa only [eq] using E.floors⟩

/-- Stronger finite-window version: one physical law is selected before every
cutoff order and geometric query, uniformly over the actual nonempty host. -/
theorem finite_window_moments : ∀ᶠ n : ℕ in atTop,
    ∀X : ℝ,(R n:ℝ)≤X→X≤(n:ℝ)^(1/1000:ℝ)→
    ∃c : ℝ,0<c ∧ realWidth c n=X ∧
      ∀host : Finset GridPoint,0<(HostAxisMass.allowed n host).length→
      ∃E : HostPopulation.Construction c n host,
        HostThird.NearUnit E ∧ HostPopulation.PatternLaw E ∧ 0<E.μ ∧
        Window E ∧ HostThird.LoadWindow (HostTransfer.modelData E) ∧
        X/2≤(E.H:ℝ) ∧ (E.H:ℝ)≤X ∧
        (∀N≤n,CyclicProjection.halfBand N E.H=⌊(N:ℝ)/X⌋₊) ∧
        ∀k : ℕ,PhysicalMoments E (momentError n X k) := by
  filter_upwards [parameters,source,elementary_windows,physical_moments_all_orders]
    with n choose src windows moments
  intro X lower upper
  obtain ⟨P⟩:=choose X lower upper
  refine ⟨P.c,P.positive_c,P.real_width,?_⟩
  intro host positive
  obtain ⟨E,aw,bw,_,_,law,mu⟩:=src X P host
  have wide : (E.H:ℝ)≤X:=by simpa only [P.real_width] using E.bandwidth.2
  obtain ⟨w,load⟩:=windows E ⟨aw,bw⟩ (wide.trans upper)
  have small : X≤(n:ℝ):=upper.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast E.positive : (1:ℝ)≤n) (by norm_num : (1/1000:ℝ)≤1))
  obtain ⟨half,_,floors⟩:=implemented_bounds E P.real_width small
  refine ⟨E,⟨aw,bw⟩,law,mu,w,load positive,half,wide,floors,?_⟩
  intro k
  exact (moments P.c host E law w (load positive) k).mono
    (momentError_mono_bandwidth n k (by linarith only [w.width]) wide)

/-- The full H≥R, log H=o(log n) scope of the manuscript transfer lemma. -/
theorem prescribed_moment_transfer (H : ℕ→ℝ) (allowed : Admissible H) :
    ∀ᶠ n : ℕ in atTop,∃c : ℝ,0<c ∧ realWidth c n=H n ∧
      ∀host : Finset GridPoint,0<(HostAxisMass.allowed n host).length→
      ∃E : HostPopulation.Construction c n host,
        HostThird.NearUnit E ∧ HostPopulation.PatternLaw E ∧ 0<E.μ ∧
        Window E ∧ HostThird.LoadWindow (HostTransfer.modelData E) ∧
        H n/2≤(E.H:ℝ) ∧ (E.H:ℝ)≤H n ∧
        (∀N≤n,CyclicProjection.halfBand N E.H=⌊(N:ℝ)/(H n)⌋₊) ∧
        ∀k : ℕ,PhysicalMoments E (momentError n (H n) k) := by
  filter_upwards [finite_window_moments,allowed.lower,allowed.subpower (1/1000) (by norm_num)]
    with n result lower upper
  exact result (H n) lower upper

/-- In particular the actual source is available at the prescribed H=log n,
not only the scalar asymptotic bound on its error formula. -/
theorem logarithmic_moment_transfer : ∀ᶠ n : ℕ in atTop,
    ∃c : ℝ,0<c ∧ realWidth c n=Real.log (n:ℝ) ∧
      ∀host : Finset GridPoint,0<(HostAxisMass.allowed n host).length→
      ∃E : HostPopulation.Construction c n host,
        HostThird.NearUnit E ∧ HostPopulation.PatternLaw E ∧ 0<E.μ ∧
        Window E ∧ HostThird.LoadWindow (HostTransfer.modelData E) ∧
        Real.log (n:ℝ)/2≤(E.H:ℝ) ∧ (E.H:ℝ)≤Real.log (n:ℝ) ∧
        (∀N≤n,CyclicProjection.halfBand N E.H=⌊(N:ℝ)/Real.log (n:ℝ)⌋₊) ∧
        ∀k : ℕ,PhysicalMoments E (momentError n (Real.log (n:ℝ)) k) :=
  prescribed_moment_transfer (fun n=>Real.log (n:ℝ)) logarithmic_admissible

end
end NoFourCircle.PrescribedBandwidth
