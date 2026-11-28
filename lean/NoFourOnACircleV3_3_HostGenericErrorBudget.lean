import NoFourOnACircleV3_3_HostGenericLargeOrder
import NoFourOnACircleV3_3_HostGenericZeroBudget
import NoFourOnACircleV3_3_HostGenericCrudeBudget

/-! # One two-term error for all physical moment estimates and all orders -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open Filter PaperScale Real
noncomputable section
set_option maxHeartbeats 1100000

def rawError (n : ℕ) (H : ℝ) (k : ℕ) : ℝ :=
  24*sourceError n H k+20000*H^(2000:ℝ)*256^k/(k.factorial:ℝ)+10*H^2600/n

theorem rawError_le_momentError (n : ℕ) (H : ℝ) (k : ℕ) (np : 1≤n) (hh : 100≤H) :
    rawError n H k≤momentError n H k := by
  have hp : 0≤H:=by linarith
  have poly:=polynomial_boundary n k 2600 H np hh (by decide)
  let V:=(H+2)*((k:ℝ)+2)
  have v34 : 34≤V:=by dsimp only [V];nlinarith only [hh,Nat.cast_nonneg (α:=ℝ) k,mul_nonneg hp (Nat.cast_nonneg k)]
  have vp : 0<V:=by linarith
  have lv : 0≤log V:=Real.log_nonneg (by linarith)
  have extra : (34:ℝ)≤exp (((k:ℝ)+1)*log V) := by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<34)]
    apply Real.exp_le_exp.mpr
    have log34:=Real.log_le_log (by norm_num : (0:ℝ)<34) v34
    nlinarith only [log34,mul_nonneg (Nat.cast_nonneg k) lv]
  have src := source_nonnegative n H k
  have growth : 34*sourceError n H k≤
      (n:ℝ)^(-(2/5):ℝ)*exp (20001*((k:ℝ)+1)*log V) := by
    calc
      _≤sourceError n H k*exp (((k:ℝ)+1)*log V):=by
        simpa only [mul_comm (sourceError n H k) 34] using mul_le_mul_of_nonneg_left extra src
      _=_:=by
        unfold sourceError
        rw [mul_assoc,←Real.exp_add]
        congr 1
        apply congrArg exp
        dsimp only [V]
        ring
  have tail : 20000*H^(2000:ℝ)*256^k/(k.factorial:ℝ)≤
      20001*H^(2000:ℝ)*256^k/(k.factorial:ℝ):=by gcongr;norm_num
  have scaled:=mul_le_mul_of_nonneg_left poly (by norm_num : (0:ℝ)≤10)
  unfold rawError momentError
  change _≤(n:ℝ)^(-(2/5):ℝ)*exp (20001*((k:ℝ)+1)*log V)+_
  rw [←mul_div_assoc] at scaled
  linarith only [growth,tail,scaled]

theorem raw_zero_bound (n : ℕ) (H : ℝ) (np : 1≤n) (hh : 100≤H) :
    rawError n H 0≤H^50000 := by
  have crude:=crude_budget n np H hh
  have src:=source_nonnegative n H 0
  unfold rawError
  norm_num only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
  rw [show H^(2000:ℝ)=H^(2000:ℕ) from Real.rpow_natCast H 2000]
  linarith only [crude,src]

/-- A genuine finite-table proof in its 4k range extends to every k: outside
that range, the same displayed first error pays the proved order-zero cap.
This in particular supplies the manuscript's stated 3k range. -/
theorem all_order_transfer : ∀ᶠ n : ℕ in atTop,
    ∀H : ℝ,100≤H→(R n:ℝ)≤H→∀D : ℝ,0≤D→∀X : ℝ,
      (∀k : ℕ,68+4*k≤R n→X≤rawError n H k/D)→
      ∀k : ℕ,X≤momentError n H k/D := by
  have logs:=(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 6800000
  filter_upwards [eventual_large_order 50000,logs,eventually_ge_atTop 1] with n large logn np
  change 6800000≤log (n:ℝ) at logn
  have rank : 68≤R n := by
    apply Nat.le_floor
    change (68:ℝ)≤log (n:ℝ)/100000
    linarith only [logn]
  intro H hh above D d0 X table k
  by_cases allowed : 68+4*k≤R n
  · exact (table k allowed).trans (div_le_div_of_nonneg_right (rawError_le_momentError n H k np hh) d0)
  · have zero:=table 0 (by simpa using rank)
    have paid:=((raw_zero_bound n H np hh).trans (large H above k allowed)).trans (source_le_momentError n H k hh)
    exact zero.trans (div_le_div_of_nonneg_right paid d0)

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
