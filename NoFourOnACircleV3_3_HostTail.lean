import NoFourOnACircleV3_3_HostSecondSampler
import NoFourOnACircleV3_2_TailRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The exponential probability of rejecting a thinning, at the manuscript's
slack and input-degree scales. -/
namespace NoFourCircle.HostTail
open FirstLineGraph FirstDirections FiniteTypedHypergraph PaperScale SecondGraph
noncomputable section

private theorem window_count {n : ℕ} (hn : 1≤n) (w : Window n) (old : Finset (Site n)) :
    (G₂ n old).vertexCount≤n^3 := by
  have nr : (1:ℝ)≤n := by exact_mod_cast hn
  have Bn : B n≤n := by
    exact_mod_cast w.lower.trans (Real.rpow_le_self_of_one_le nr (by norm_num : (1/100000:ℝ)≤1))
  rw [(counts old).2.1]
  have x : 2*(inventory (R n)).length ≤ 100*(R n)^2 := (second_rank _ w.positiveR).2
  rw [show n^3=n*(n*n) by ring]
  exact Nat.mul_le_mul_right _ ((x.trans w.rank).trans Bn)

theorem thinning_exponential : ∀ᶠ n : ℕ in Filter.atTop, ∀(host : Finset GridPoint) (old : Finset (Site n)) (H σ : ℚ),
    (hp : 2<H) → 0≤σ → σ≤1 → (n:ℝ)^(-(1/20):ℝ)≤(σ:ℝ) →
    (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ) →
    (HostSecondSampler.failMass host old H σ hp:ℝ)≤Real.exp (-(n:ℝ)^(4/5:ℝ)) := by
  have grow : ∀ᶠ n : ℕ in Filter.atTop, 5≤(n:ℝ)^(1/20:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : 0<(1/20:ℝ))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 5
  filter_upwards [eventually_window,Filter.eventually_ge_atTop (1:ℕ),grow] with n w hn large
  intro host old H σ hp s0 s1 scale Dlo
  let N := (n:ℝ)
  let Z := (σ:ℝ)
  let V := (W H:ℝ)
  let r := (R n:ℝ)
  have base : 1≤N := by dsimp only [N];exact_mod_cast hn
  have np : 0<N := lt_of_lt_of_le zero_lt_one base
  have sp : 0≤Z := by dsimp only [Z];exact_mod_cast s0
  have su : Z≤1 := by dsimp only [Z];exact_mod_cast s1
  have vp : 0<V := by dsimp [V];exact_mod_cast (show 0<(1+H)^4 from pow_pos (by linarith) _)
  have rp : 0<r := by dsimp only [r];exact_mod_cast w.positiveR
  have rank : 100*r^2 ≤ N^(1/100000:ℝ) := (show (100:ℝ)*r^2≤(B n:ℝ) by dsimp only [r];exact_mod_cast w.rank).trans w.lower
  have lower : N^(98/100:ℝ) ≤ (1+2*Z)*N/V := by
    simpa only [D₂,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast] using Dlo
  have rpowprod (a b : ℝ) : N^a*N^b=N^(a+b) := (Real.rpow_add np a b).symm
  have sq : N^(-(1/10):ℝ) ≤ Z^2 := calc
    _ = N^(-(1/20):ℝ)*N^(-(1/20):ℝ) := by rw [rpowprod];norm_num
    _ ≤ _ := by simpa [sq] using mul_self_le_mul_self (Real.rpow_nonneg np.le _) scale
  have est : N^(17/20:ℝ) ≤ Z^2*((1/(2*r)^2)*N/V)/8 := by
    have nV : N^(98/100:ℝ)*V ≤3*N := ((le_div_iff₀ vp).mp lower).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr su) np.le])
    have rankV := mul_le_mul_of_nonneg_right rank (le_of_lt vp)
    have ex : N^(17/20:ℝ)*N^(1/100000:ℝ)≤ N^(-(1/10):ℝ)*N^(98/100:ℝ) := by
      rw [rpowprod,rpowprod];apply Real.rpow_le_rpow_of_exponent_le base;norm_num
    have adjusted := mul_le_mul_of_nonneg_right ex vp.le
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
  have cap : ((G₂ n old).vertexCount:ℝ)≤N^3 := by dsimp only [N];exact_mod_cast window_count hn w old
  have start:=HostSecondSampler.failed_degree_mass w host old H σ hp ⟨s0,s1⟩
  have donee : -(Z^2)*((1/(2*r)^2)*N/V)/8 ≤ -(N^(17/20:ℝ)) := by linarith only [est]
  refine start.trans ((mul_le_mul cap (Real.exp_le_exp.mpr donee) (Real.exp_pos _).le (by positivity)).trans ?_)
  have eq : N^3=Real.exp (3*Real.log N) := by
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log np]
  rw [eq,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [convex])
theorem thinning_reciprocal : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (host : Finset GridPoint) (old : Finset (Site n)) (H σ : ℚ) (hh : 2 < H),
    0 ≤ σ → σ ≤ 1 → (n : ℝ)^(-(1/20) : ℝ) ≤ (σ : ℝ) →
    (n : ℝ)^(98/100 : ℝ) ≤ (D₂ n H σ : ℝ) →
    HostSecondSampler.failMass host old H σ hh ≤ 1 / (n : ℚ) := by
  filter_upwards [thinning_exponential, SecondGraph.exp_le_reciprocal] with n tail est
  intro host old H σ hh nn high scales cut
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
    (tail host old H σ hh nn high scales cut).trans est

end
end NoFourCircle.HostTail
