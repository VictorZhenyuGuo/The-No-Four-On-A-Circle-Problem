import NoFourOnACircleV3_2_FrozenMomentRate
import NoFourOnACircleV3_3_HostConstruction

/-! # A rational error budget on the prescribed real bandwidth scale -/
namespace NoFourCircle.HostFrozenLine
open FrozenLine Filter TwoColourPopulation ThirdLayer.PopulationTransfer BandwidthImplementation
noncomputable section
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

/-- Rounding the real bandwidth upwards controls both the source error and
the single-cell boundary correction with one rational tolerance. -/
theorem real_zero_rate {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,∀(host : Finset GridPoint) (E : HostPopulation.Construction c n host),
    (100:ℝ)≤E.H → ∃δ : ℚ,0≤δ ∧ envelope n E.H 2≤(δ:ℝ) ∧ E.H/(n:ℚ)≤δ ∧
      4*(δ:ℝ)≤(realWidth c n)^(-20:ℝ) := by
  have grow:=((tendsto_rpow_atTop (by norm_num : 0<(399/1000:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 4
  filter_upwards [width_range (mul_pos (by norm_num : (0:ℝ)<832) cp),grow] with n wid large
  intro host E hh
  let G:=realWidth c n
  let T:=⌈G⌉₊
  have x0 : 0<(E.H:ℝ) := by linarith only [hh]
  have g100 : (100:ℝ)≤G :=hh.trans E.bandwidth.2
  have g0 : 0<G:=by linarith only [g100]
  have gt : G≤(T:ℝ) := Nat.le_ceil G
  have t100 := g100.trans gt
  have tx : (E.H:ℝ)≤(T:ℝ):=E.bandwidth.2.trans gt
  have t2 : (T:ℝ)≤G^2:=by
    have f:=Nat.ceil_lt_add_one g0.le
    change (T:ℝ)<G+1 at f
    nlinarith only [f,g100,sq_nonneg (G-1)]
  have pw : (T:ℝ)^416≤(n:ℝ)^(1/1000:ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg T) t2 416).trans
    apply le_trans _ wid.2
    rw [←pow_mul]
    change (Real.exp (c*_))^(2*416)≤Real.exp ((832*c)*_)
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    apply le_of_eq
    ring
  have rn : (1:ℝ)≤n := by exact_mod_cast E.positive
  have tpos : (0:ℚ)<T:=by exact_mod_cast (show 0<(T:ℝ) by linarith only [t100])
  have hn : (0:ℚ)<n := by exact_mod_cast E.positive
  have hq : E.H≤(T:ℚ):=by exact_mod_cast tx
  have R:=frozen_scalar_choice n (T:ℚ) rn (by exact_mod_cast t100) (by exact_mod_cast pw) large
  let δ : ℚ :=1/(4*(T:ℚ)^20)
  refine ⟨δ,by dsimp [δ];positivity,?_,(div_le_div_of_nonneg_right hq hn.le).trans R.2,?_⟩
  · apply le_trans _ R.1
    unfold envelope
    push_cast
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right (add_le_add tx le_rfl) (by positivity))
  · have e : 4*(δ:ℝ)=1/(T:ℝ)^20:=by dsimp [δ];push_cast;field_simp
    rw [e,Real.rpow_neg g0.le,show (20:ℝ)=(20:ℕ) by norm_num,Real.rpow_natCast,one_div]
    exact inv_anti₀ (pow_pos g0 _) (pow_le_pow_left₀ g0.le gt 20)

end
end NoFourCircle.HostFrozenLine
