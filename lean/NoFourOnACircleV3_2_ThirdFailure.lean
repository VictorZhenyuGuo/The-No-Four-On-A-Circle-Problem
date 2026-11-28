import NoFourOnACircleV3_2_ThirdHistory
import NoFourOnACircleV3_2_ExponentialTail
namespace NoFourCircle.ThirdGraph.History
open FirstDirections SecondGraph FirstLineGraph SecondMatching PaperScale NibbleProcess Filter
noncomputable section

theorem thinning_failure : ∀ᶠ n : ℕ in atTop,∀(_w : Window n) (h : ThirdGraph.History n),
    (n:ℝ)^(-(1/20):ℝ)≤(h.σ:ℝ) → (h.failure:ℝ)≤Real.exp (-(n:ℝ)^(4/5:ℝ)) := by
  have grow (e : ℝ) (ep : 0<e) (K : ℝ) : ∀ᶠ n : ℕ in atTop,K≤(n:ℝ)^e :=
    ((tendsto_rpow_atTop ep).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K
  filter_upwards [eventually_ge_atTop (1:ℕ),grow (1/20) (by norm_num) 5,grow (1/100) (by norm_num) 3] with n hn large large3
  intro w h scale
  let N := (n:ℝ)
  let Z := (h.σ:ℝ)
  let V := (h.W:ℝ)
  let r := (R n:ℝ)
  have base : 1≤N := by dsimp only [N];exact_mod_cast hn
  have np : 0<N := lt_of_lt_of_le zero_lt_one base
  have sp : 0≤Z := by dsimp only [Z];exact_mod_cast h.slack.1
  have su : Z≤1 := by dsimp only [Z];exact_mod_cast h.slack.2
  have vp : 0<V := by dsimp [V];exact_mod_cast h.wp
  have rp : 0<r := by dsimp only [r];exact_mod_cast w.positiveR
  have rank : 100*r^2 ≤ N^(1/100000:ℝ) := (show (100:ℝ)*r^2≤(B n:ℝ) by dsimp only [r];exact_mod_cast w.rank).trans w.lower
  have lower : N^(98/100:ℝ) ≤ (1+Z)*N/V := by
    simpa only [D₃,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast] using h.lower
  have rpowprod (a b : ℝ) : N^a*N^b=N^(a+b) := (Real.rpow_add np a b).symm
  have sq : N^(-(1/10):ℝ) ≤ Z^2 := calc
    _ = N^(-(1/20):ℝ)*N^(-(1/20):ℝ) := by rw [rpowprod];norm_num
    _ ≤ _ := by simpa [sq] using mul_self_le_mul_self (Real.rpow_nonneg np.le _) scale
  have est : N^(17/20:ℝ) ≤ Z^2*((1/(2*r)^2)*N/V)/32 := by
    have nV : N^(98/100:ℝ)*V ≤2*N := ((le_div_iff₀ vp).mp lower).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr su) np.le])
    have rankV := mul_le_mul_of_nonneg_right rank (le_of_lt vp)
    have gain : 3*N^(17/20:ℝ)*N^(1/100000:ℝ)≤N^(-(1/10):ℝ)*N^(98/100:ℝ):=by
      calc
        _≤N^(1/100:ℝ)*N^(17/20:ℝ)*N^(1/100000:ℝ):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right large3 (Real.rpow_nonneg np.le _)) (Real.rpow_nonneg np.le _)
        _≤_:=by rw [rpowprod,rpowprod,rpowprod];apply Real.rpow_le_rpow_of_exponent_le base;norm_num
    have adjusted := mul_le_mul_of_nonneg_right gain vp.le
    have combined := mul_le_mul_of_nonneg_left nV (Real.rpow_nonneg np.le (-(1/10):ℝ))
    have c1:=mul_le_mul_of_nonneg_left rankV (Real.rpow_nonneg np.le (17/20))
    have c2:=mul_le_mul_of_nonneg_right sq np.le
    field_simp [ne_of_gt rp,ne_of_gt vp]
    have massPos : 0≤N^(17/20:ℝ)*r^2*V := by positivity
    linarith only [c1,adjusted,combined,c2,massPos]
  have convex : 3*Real.log N + N^(4/5:ℝ) ≤ N^(17/20:ℝ) := by
    have lx:=Real.log_le_rpow_div np.le (by norm_num : 0<(4/5:ℝ))
    have mx:=mul_le_mul_of_nonneg_left large (Real.rpow_nonneg np.le (4/5:ℝ))
    change N^(4/5:ℝ)*5 ≤ N^(4/5:ℝ)*N^(1/20:ℝ) at mx
    rw [rpowprod] at mx
    norm_num at mx
    linarith only [lx,mx,Real.rpow_nonneg np.le (4/5)]
  have count : 3*(inventory (R n)).length≤n:=by
    have ranks:=ThirdGraph.rank (R n) w.positiveR
    rw [←ranks.1];apply ((ranks.2.2.trans w.rank).trans ?_)
    exact_mod_cast w.lower.trans (Real.rpow_le_self_of_one_le base (by norm_num : (1/100000:ℝ)≤1))
  have cap : (h.G.vertexCount:ℝ)≤N^3 := by
    change (_:ℝ)≤(n:ℝ)^3
    exact_mod_cast (show h.G.vertexCount≤n^3 by apply (ThirdGraph.vertex_bound h.old).trans;rw [show n^3=n*(n*n) by ring];exact Nat.mul_le_mul_right _ count)
  let θ : ℚ:=1/(2*(R n:ℚ))^2
  have floor i : θ≤coeff (R n) i:=by
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [θ,coeff_cast,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] using (type_range w.positiveR i).1
  have start:=ThirdClipping.thinning_tail h.G h.base h.raw (coeff (R n)) n h.σ h.W θ h.wp (Nat.cast_nonneg n) h.slack
    (by dsimp [θ];positivity) floor h.bound
  have saved : (h.failure:ℝ)≤h.G.vertexCount*Real.exp (-(Z^2)*((1/(2*r)^2)*N/V)/32):=by
    simpa only [θ,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] using start
  have donee : -(Z^2)*((1/(2*r)^2)*N/V)/32 ≤ -(N^(17/20:ℝ)) := by linarith only [est]
  refine saved.trans ((mul_le_mul cap (Real.exp_le_exp.mpr donee) (Real.exp_pos _).le (by positivity)).trans ?_)
  have eq : N^3=Real.exp (3*Real.log N) := by
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log np]
  rw [eq,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [convex])

end
end NoFourCircle.ThirdGraph.History
