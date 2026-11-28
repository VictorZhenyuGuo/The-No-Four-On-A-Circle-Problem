import NoFourOnACircleV3_3_PrescribedBandwidthParameters

/-! The manuscript's general log H=o(log n) hypothesis. -/
namespace NoFourCircle.PrescribedBandwidth
open Filter Real PaperScale
noncomputable section

/-- Exactly the two asymptotic bandwidth hypotheses stated in the paper. -/
structure Admissible (H : ℕ→ℝ) : Prop where
  lower : ∀ᶠn : ℕ in atTop,(R n:ℝ)≤H n
  sublog : Asymptotics.IsLittleO atTop (fun n=>log (H n)) (fun n=>log (n:ℝ))

theorem Admissible.positive {H : ℕ→ℝ} (h : Admissible H) : ∀ᶠn : ℕ in atTop,0<H n := by
  filter_upwards [h.lower,eventually_window] with n lower w
  exact lt_of_lt_of_le (by exact_mod_cast w.positiveR : (0:ℝ)<R n) lower

/-- Every fixed positive power of n eventually dominates the prescribed H. -/
theorem Admissible.subpower {H : ℕ→ℝ} (h : Admissible H) (a : ℝ) (ap : 0<a) :
    ∀ᶠn : ℕ in atTop,H n≤(n:ℝ)^a := by
  filter_upwards [h.sublog.bound ap,h.positive,eventually_ge_atTop (2:ℕ)] with n bound hp large
  have nn : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have ln : 0≤log (n:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  simp only [Real.norm_eq_abs,abs_of_nonneg ln] at bound
  have logs : log (H n)≤log (n:ℝ)*a:=by
    have z:=le_abs_self (log (H n))
    nlinarith only [z,bound]
  calc
    H n=exp (log (H n)):=(Real.exp_log hp).symm
    _≤exp (log (n:ℝ)*a):=Real.exp_le_exp.mpr logs
    _=(n:ℝ)^a:=(Real.rpow_def_of_pos nn _).symm

/-- The power window used in all clipping/degree and deletion estimates. -/
theorem Admissible.power_bound {H : ℕ→ℝ} (h : Admissible H) (d : ℕ) (a : ℝ) (ap : 0<a) :
    ∀ᶠn : ℕ in atTop,(H n)^d≤(n:ℝ)^a := by
  by_cases dz : d=0
  · subst d
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n large
    simpa using Real.one_le_rpow (by exact_mod_cast large : (1:ℝ)≤n) ap.le
  · have dp : (0:ℝ)<d:=by exact_mod_cast Nat.pos_of_ne_zero dz
    filter_upwards [h.subpower (a/(d:ℝ)) (div_pos ap dp),h.positive,eventually_ge_atTop (1:ℕ)] with n cap hp large
    have nn : (0:ℝ)≤n:=Nat.cast_nonneg n
    have p:=pow_le_pow_left₀ hp.le cap d
    rw [←Real.rpow_mul_natCast nn,div_mul_cancel₀ a (ne_of_gt dp)] at p
    exact p

/-- The commonly used logarithmic choice satisfies the exact general hypotheses. -/
theorem logarithmic_admissible : Admissible (fun n : ℕ=>log (n:ℝ)) := by
  constructor
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n large
    have ln : 0≤log (n:ℝ):=Real.log_nonneg (by exact_mod_cast large)
    exact (Nat.floor_le (by positivity : 0≤log (n:ℝ)/100000)).trans (by linarith only [ln])
  · exact Real.isLittleO_log_id_atTop.comp_tendsto
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

end
end NoFourCircle.PrescribedBandwidth
