import NoFourOnACircleV3_2_PaperScale
import NoFourOnACircleV3_1_Asymptotics

/-! # Removing the floor from the physical cutoff and taking the limit -/
namespace NoFourCircle.SquareDeletion
open PaperScale Filter
open scoped Topology

theorem rank_twenty : ∀ᶠ n : ℕ in atTop,20≤R n:=by
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2000000] with n h
  apply Nat.le_floor
  change 2000000≤Real.log n at h
  change (20:ℝ)≤Real.log (n:ℝ)/100000
  linarith only [h]

theorem natural_rate {g : ℕ→ℝ} {B : ℚ} (b : 0≤B)
    (bound : ∀ᶠ n : ℕ in atTop,5*(n:ℝ)/2-(B:ℝ)*n/(R n:ℝ)≤g n) :
    ∀ᶠ n : ℕ in atTop,5*(n:ℝ)/2-(200000*(B:ℝ))*n/Real.log n≤g n:=by
  filter_upwards [bound,rank_twenty,eventually_ge_atTop 2] with n h hr hn
  have rp : 0<(R n:ℝ):=by exact_mod_cast (show 0<R n by omega)
  have r1 : (1:ℝ)≤R n:=by exact_mod_cast (show 1≤R n by omega)
  have logp : 0<Real.log n:=Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have floor : Real.log n/100000<(R n:ℝ)+1:=Nat.lt_floor_add_one _
  have logle : Real.log n≤200000*(R n:ℝ):=by linarith only [floor,r1]
  have bn : 0≤(B:ℝ)*n:=mul_nonneg (by exact_mod_cast b) (Nat.cast_nonneg n)
  have ls:=mul_le_mul_of_nonneg_left logle bn
  have d : (B:ℝ)*n/(R n:ℝ)≤(200000*(B:ℝ))*n/Real.log n:=
    (div_le_div_iff₀ rp logp).mpr (by linarith only [ls])
  linarith only [h,d]

theorem limit_from_rate {g : ℕ→ℝ} {C : ℝ} (bounds : ∀ᶠ n : ℕ in atTop,
    5*(n:ℝ)/2-C*n/Real.log n≤g n ∧ g n≤5*(n:ℝ)/2) :
    Tendsto (fun n : ℕ=>g n/n) atTop (𝓝 (5/2:ℝ)):=by
  have decay : Tendsto (fun n : ℕ=>C/Real.log n) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have lower : Tendsto (fun n : ℕ=>(5/2:ℝ)-C/Real.log n) atTop (𝓝 (5/2:ℝ)):=by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(5/2:ℝ))).sub decay
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [bounds,eventually_ge_atTop 1] with n b h
    apply (le_div_iff₀ (by exact_mod_cast h : (0:ℝ)<n)).mpr
    exact (le_of_eq (by ring)).trans b.1
  · filter_upwards [bounds,eventually_ge_atTop 1] with n b h
    apply (div_le_iff₀ (by exact_mod_cast h : (0:ℝ)<n)).mpr
    exact b.2.trans_eq (by ring)

end NoFourCircle.SquareDeletion
