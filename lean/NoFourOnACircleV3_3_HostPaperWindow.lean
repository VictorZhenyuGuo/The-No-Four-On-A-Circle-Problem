import NoFourOnACircleV3_3_HostThirdPaperTrials
import NoFourOnACircleV3_2_OuterPaperWindow

/-! # A common bandwidth window for the actual source on every host -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstSource FirstDirections PaperScale SquareReference BandwidthImplementation PopulationTransfer
noncomputable section

structure MomentPaperWindow {c n host} (E : HostPopulation.Construction c n host) : Prop where
  first : 0≤E.α ∧ E.α≤1
  second : 0≤E.β ∧ E.β≤1
  trial : ∀a,0≤(HostTransfer.modelData E).occupancy a ∧ (HostTransfer.modelData E).occupancy a≤1
  width : (100:ℝ)≤E.H
  small : 2*SecondGraph.W E.H≤n
  rate : oneRootError c n (truncationOrder n)≤(realWidth c n)^(-20:ℝ)
  reserve : oneRootError c n (truncationOrder n)≤(realWidth c n)^(-21:ℝ)

private theorem eventually_probe_small {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,∀ (host : Finset GridPoint) (E : HostPopulation.Construction c n host),2*SecondGraph.W E.H≤n:=by
  have high:=((tendsto_rpow_atTop (by norm_num : 0<(999/1000:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 32
  filter_upwards [HostThird.width_power cp 4 (by decide),high] with n cap large
  intro host E
  have np : (0:ℝ)<n:=by exact_mod_cast E.positive
  have H1 : 1≤(E.H:ℝ):=by exact_mod_cast (show 1≤E.H by linarith only [E.width])
  have reach:=mul_le_mul large (cap host E) (pow_nonneg (by linarith only [H1] : (0:ℝ)≤E.H) 4) (Real.rpow_nonneg np.le _)
  change 32*(E.H:ℝ)^4≤(n:ℝ)^(999/1000:ℝ)*(n:ℝ)^(1/1000:ℝ) at reach
  rw [←Real.rpow_add np] at reach
  norm_num at reach
  have small:=calc
    (2:ℝ)*(1+(E.H:ℝ))^4 ≤ 2*(2*(E.H:ℝ))^4 := by gcongr;linarith only [H1]
    _ = 32*(E.H:ℝ)^4 := by ring
    _ ≤ _ :=reach
  exact_mod_cast small

theorem paper_host_window : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∀host : Finset GridPoint,∃E : HostPopulation.Construction c n host,
      HostThird.NearUnit E ∧ MomentPaperWindow E ∧ HostPopulation.PatternLaw E ∧
      0<E.μ ∧ 68+4*truncationOrder n≤R n := by
  obtain ⟨c,cp,rate⟩:=ExponentialBandwidth.paper_bandwidth 20001 2001 256 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c,cp,?_⟩
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [rate 68,HostThird.paper_host_trials cp,lg.eventually_ge_atTop 10000000,
    complete_table_rank,eventually_probe_small cp] with n data give big dim sm
  intro host
  let k:=truncationOrder n
  let G:=realWidth c n
  change 1≤k ∧ 68+3*k≤R n ∧ _+_≤G^(-20:ℝ) at data
  obtain ⟨E,near,law,mu,aa,bb,trial⟩:=give host
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at big
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [big]
  have hh : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  have gb : 1≤G:=by have e:=E.bandwidth.2;change (E.H:ℝ)≤G at e;linarith only [hh,e]
  have reserve :=one_root_reserve c n k gb data.2.2
  have firstRate : oneRootError c n k≤G^(-20:ℝ):=reserve.trans (Real.rpow_le_rpow_of_exponent_le gb (by norm_num))
  exact ⟨E,near,⟨aa,bb,trial,hh,sm host E,firstRate,reserve⟩,law,mu,dim⟩

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
