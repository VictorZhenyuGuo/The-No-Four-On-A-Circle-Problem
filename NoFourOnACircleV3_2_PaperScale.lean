import NoFourOnACircleV3_1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace NoFourCircle.PaperScale

set_option exponentiation.threshold 310000

open Filter Real
open scoped Topology

noncomputable def x (n : ℕ) : ℝ := (n : ℝ)^(1/100000 : ℝ)
noncomputable def B (n : ℕ) : ℕ := ⌊x n⌋₊
noncomputable def R (n : ℕ) : ℕ := ⌊Real.log n/100000⌋₊

/-- The original real scale, with its fractional power and natural logarithm. -/
structure Window (n : ℕ) : Prop where
  huge : 2^100000 ≤ B n
  rank : 100*(R n)^2 ≤ B n
  positiveR : 0 < R n
  logScale : 2^(R n) ≤ B n
  lower : (B n : ℝ) ≤ x n
  upper : x n ≤ 2*(B n : ℝ)
  comparable : n ≤ (B n)^100001

private theorem root_power (n k : ℕ) : (x n)^k=(n : ℝ)^((k : ℝ)/100000) := by
  rw [x,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring

private theorem rank_of_exp (r : ℕ) (h : 20≤r) : 100*r^2≤2^r := by
  induction r,h using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    calc 100*(r+1)^2 ≤ 2*(100*r^2) := by nlinarith [Nat.mul_self_le_mul_self hr]
         _ ≤ 2*2^r := Nat.mul_le_mul_left 2 ih
         _ = 2^(r+1) := by rw [pow_succ, Nat.mul_comm]

theorem eventually_window : ∀ᶠ n : ℕ in atTop, Window n := by
  have hg : Tendsto x atTop atTop := by
    apply (tendsto_rpow_atTop (by norm_num : 0 < (1/100000 : ℝ))).comp
    exact tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually_ge_atTop ((2:ℝ)^100000), hg.eventually_ge_atTop (Real.exp 1), eventually_ge_atTop 1] with n big ex n1
  have x0 : 0 < x n := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
  have xl : (B n : ℝ) ≤ x n := Nat.floor_le x0.le
  have xu : x n < (B n : ℝ)+1 := Nat.lt_floor_add_one _
  have huge : 2^100000 ≤ B n := Nat.le_floor (by exact_mod_cast big)
  have h20 : 40000≤B n := (show 40000≤(2:ℕ)^100000 from
    (by decide : 40000≤2^16).trans (Nat.pow_le_pow_right (by decide) (by decide))).trans huge
  have B1 : (1:ℝ)≤B n := by exact_mod_cast (show 1≤B n by omega)
  have eq : Real.log (x n)=Real.log n /100000 := by
    rw [x,Real.log_rpow (by exact_mod_cast (show 0<n by omega))]
    ring
  have logx : 1 ≤ Real.log (x n) := by
    exact (Real.le_log_iff_exp_le x0).2 ex
  have r1 : 1≤R n := Nat.le_floor (by simpa only [Nat.cast_one,←eq] using logx)
  have rlog : (R n : ℝ)≤Real.log (x n) := by
    rw [eq]
    exact Nat.floor_le (by linarith)
  have rr : 2^(R n) ≤ B n := by
    apply Nat.le_floor
    calc ((2^(R n):ℕ):ℝ) = (2:ℝ)^(R n) := by push_cast; rfl
         _ ≤ (Real.exp 1)^(R n) := by
            apply pow_le_pow_left₀ (by norm_num)
            linarith [Real.add_one_le_exp 1]
         _ = Real.exp (R n) := Real.exp_one_pow _
         _ ≤ x n := by simpa only [Real.exp_log x0] using Real.exp_le_exp.mpr rlog
  have rk : 100*(R n)^2 ≤ B n := by
    by_cases r20 : 20 ≤ R n
    · exact (rank_of_exp _ r20).trans rr
    · have v := Nat.pow_le_pow_left (by omega : R n≤20) 2
      omega
  have upper : x n ≤ 2*(B n : ℝ) := by linarith only [xu,B1]
  refine ⟨huge,rk,r1,rr,xl,upper,?_⟩
  have h := pow_le_pow_left₀ x0.le upper 100000
  rw [root_power,show ((100000:ℕ):ℝ)/100000=1 by norm_num,Real.rpow_one,mul_pow] at h
  have m : (2:ℝ)^100000 ≤ B n := by exact_mod_cast huge
  have q := mul_le_mul_of_nonneg_right m (show 0≤(B n : ℝ)^100000 by positivity)
  rw [mul_comm (B n : ℝ), ←pow_succ] at q
  exact_mod_cast h.trans q


noncomputable def roundType (b : ℕ) (u : ℝ) : ℚ :=
  if 2*u≤1 then (⌊(b : ℝ)^2*u⌋₊ : ℚ)/(b : ℚ)^2 else 1

noncomputable def roundDegree (b : ℕ) (d : ℝ) : ℚ :=
  (⌈d⌉₊ : ℚ)*(1+1/(b : ℚ))

/-- Rounding below the weak/strong threshold keeps its exact cutoff,
never increases weak mass, and loses at most the multiplicative factor
that was reserved in the degree scale. -/
theorem type_rounding (b : ℕ) (h : 2≤b) (u : ℝ) (u0 : 1/(b:ℝ)≤u) (u1 : u≤1) :
    1/(b : ℝ) ≤ (roundType b u : ℝ) ∧ (roundType b u : ℝ)≤1 ∧
    (2*(roundType b u : ℝ)≤1 ↔ 2*u≤1) ∧
    (2*u≤1 → (roundType b u : ℝ)≤u) ∧ u≤(roundType b u : ℝ)*(1+1/(b : ℝ)) := by
  have bp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have bb : (2:ℝ)≤b := by exact_mod_cast h
  have up : 0≤u := (by positivity : (0:ℝ)≤1/b).trans u0
  by_cases weak : 2*u≤1
  · let v := ⌊(b : ℝ)^2*u⌋₊
    have vq : (roundType b u : ℝ)=(v:ℝ)/(b:ℝ)^2 := by simp [roundType,weak,v]
    have vz : (v : ℝ)≤(b:ℝ)^2*u := Nat.floor_le (by positivity)
    have vz' : (b:ℝ)^2*u<(v:ℝ)+1 := Nat.lt_floor_add_one _
    have bu := (div_le_iff₀ bp).1 u0
    have hv : b≤v := by
      apply Nat.le_floor
      nlinarith only [mul_le_mul_of_nonneg_left bu bp.le]
    have bv : (b:ℝ)≤v := by exact_mod_cast hv
    have w : (v:ℝ)/(b:ℝ)^2≤u := (div_le_iff₀ (sq_pos_of_pos bp)).2 (by linarith only [vz])
    rw [vq]
    refine ⟨(div_le_div_iff₀ bp (sq_pos_of_pos bp)).2 ?_,w.trans u1,
      iff_of_true (by linarith only [w,weak]) weak,fun _ => w,?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_right bv bp.le]
    · field_simp [ne_of_gt bp]
      nlinarith only [mul_lt_mul_of_pos_right vz' bp, bv]
  · rw [roundType,if_neg weak]
    push_cast
    refine ⟨(div_le_iff₀ bp).2 (by linarith),le_rfl,iff_of_false (by norm_num) weak,
      fun f => (weak f).elim,?_⟩
    linarith only [u1,(by positivity : (0:ℝ)≤1/b)]

private theorem degree_rounding (b : ℕ) (h : 2≤b) (d : ℝ) (bd : (b:ℝ)≤d) :
    d≤(roundDegree b d : ℝ) ∧ (roundDegree b d : ℝ)≤d*(1+3/(b:ℝ)) := by
  have bp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have b1 : (1:ℝ)≤b := by exact_mod_cast (show 1≤b by omega)
  have d0 : 0≤d := bp.le.trans bd
  have c1 := Nat.le_ceil d
  have c2 := Nat.ceil_lt_add_one d0
  have r : (roundDegree b d : ℝ)=(⌈d⌉₊:ℝ)*(1+1/(b:ℝ)) := by simp [roundDegree]
  rw [r]
  constructor
  · nlinarith only [c1, mul_nonneg (c1.trans' d0) (by positivity : (0:ℝ)≤1/b)]
  · have extra : 1≤d/(b:ℝ) := (le_div_iff₀ bp).2 (by simpa using bd)
    have inv : 1/(b:ℝ)≤1 := (div_le_iff₀ bp).2 (by simpa using b1)
    have close := mul_le_mul_of_nonneg_right c2.le (by positivity : 0≤1+1/(b:ℝ))
    simp only [div_eq_mul_inv] at extra inv close ⊢
    nlinarith only [close,extra,inv]


theorem Window.base {n : ℕ} (w : Window n) : 2≤B n :=
  (show 2≤2^100000 from (by decide : 2≤2^1).trans
    (Nat.pow_le_pow_right (by decide) (by decide))).trans w.huge

private theorem fractional_cap {n : ℕ} (w : Window n) (j k : ℕ) (j0 : 0<j)
    (enough : 100001≤k*j) : (n : ℝ)^(1/(j:ℝ))≤(B n : ℝ)^k := by
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt j0) (by positivity)
  rw [←Real.rpow_mul_natCast (by positivity),one_div_mul_cancel (by exact_mod_cast j0.ne'),
    Real.rpow_one,←pow_mul]
  exact_mod_cast w.comparable.trans (Nat.pow_le_pow_right (by have := w.base; omega) enough)

theorem Window.target_bound {n s : ℕ} (w : Window n) (s0 : (s:ℝ)≤(n:ℝ)^(1/10:ℝ)) :
    s≤(B n)^10001 := by
  exact_mod_cast s0.trans (fractional_cap w 10 10001 (by decide) (by decide))

theorem Window.vertex_bound {n v : ℕ} (w : Window n) (v0 : v≤n^3) :
    v≤(B n)^300003 := by
  have h := Nat.pow_le_pow_left w.comparable 3
  rw [←pow_mul] at h
  exact v0.trans h

noncomputable def codeCap (n : ℕ) := ⌊(n:ℝ)^(1/4 : ℝ)⌋₊

private theorem scale_cast (b k : ℕ) :
    ((NibbleScale.scale b (k:ℤ) : ℚ):ℝ)=(b:ℝ)^k := by
  simp [NibbleScale.scale]

private theorem weak_mass {I : Type} (ls : List I) (u : I→ℝ) (v : I→ℚ)
    (weak : ∀i, 2*v i≤1 ↔ 2*u i≤1)
    (below : ∀i,2*u i≤1 → (v i : ℝ)≤u i) :
    ((((ls.filter (fun i=>decide (2*v i≤1))).map v).sum:ℚ):ℝ)
      ≤ ((ls.filter (fun i=>decide (2*u i≤1))).map u).sum := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    by_cases h : 2*u a≤1
    · simp [h,(weak a).2 h]
      exact add_le_add (below a h) (by simpa using ih)
    · simpa [h,mt (weak a).1 h] using ih

private theorem strong_count {I : Type} (ls : List I) (u : I→ℝ) (v : I→ℚ)
    (weak : ∀i, 2*v i≤1 ↔ 2*u i≤1) :
    ls.filter (fun i=> !decide (2*v i≤1)) = ls.filter (fun i=> !decide (2*u i≤1)) := by
  have eq : (fun i=> !decide (2*v i≤1)) = (fun i=> !decide (2*u i≤1)) := by
    funext i
    by_cases h : 2*u i≤1
    · simp [h,(weak i).2 h]
    · simp [h,mt (weak i).1 h]
  rw [eq]

open NibbleSchedule

/-- The hypotheses in the original Lemma 2.1. The common list of slots
repeats each type with its declared multiplicity. -/
structure Data (n : ℕ) (G : FiniteTypedHypergraph) (k : G.VertexType→ℕ)
    (d : ℝ) (u : G.VertexType→ℝ) : Prop where
  fixed : G.FixedSlots k
  rank : (canonicalSlots G k).length≤100*(R n)^2
  degree : ∀ v, (G.degree v : ℝ)≤u (G.vertexType v)*d
  codegree : ∀v y, v≠y → (G.codegree v y:ℝ) ≤ (n:ℝ)^(1/4:ℝ)
  lowerD : (n:ℝ)^(98/100:ℝ)≤d
  upperD : d≤2*n
  typeLo : ∀i, 1/(2*(R n:ℝ))^2≤u i
  typeHi : ∀i, u i≤1
  weak : (((canonicalSlots G k).filter (fun i=>decide (2*u i≤1))).map u).sum≤80*R n
  strong : ((canonicalSlots G k).filter (fun i=> !decide (2*u i≤1))).length≤336

private theorem lower_degree {n : ℕ} (w : Window n) :
    (B n : ℝ)^98000 ≤ (n:ℝ)^(98/100:ℝ) := by
  have l := pow_le_pow_left₀ (by positivity : (0:ℝ)≤B n) w.lower 98000
  rw [root_power] at l
  convert l using 2; norm_num

private theorem base_degree {n : ℕ} (w : Window n) :
    (B n : ℝ) ≤ (n:ℝ)^(98/100:ℝ) := by
  have l : (B n:ℝ)^1≤(B n:ℝ)^98000 := pow_le_pow_right₀
    (by exact_mod_cast (show 1≤B n by have := w.base; omega)) (by decide)
  exact (by simpa using l : (B n:ℝ)≤(B n:ℝ)^98000).trans (lower_degree w)

/-- The deterministic rational parameters satisfy all scale conditions
and the actual initial type-degree bounds of the constructive nibble.
Rank zero is treated separately by the all-empty-edge matching law. -/
theorem paper_input {n : ℕ} (w : Window n) {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ}
    {d : ℝ} {u : G.VertexType→ℝ} (data : Data n G k d u) (rankPos : 0<(canonicalSlots G k).length) :
    let v := fun i=>roundType (B n) (u i)
    let d' := roundDegree (B n) d
    NibbleScale.Input G k v d' (B n) (R n) (codeCap n) ∧ G.DegreeCaps d' v := by
  let v := fun i=>roundType (B n) (u i)
  let D := roundDegree (B n) d
  have bP : (0:ℝ)<B n := by exact_mod_cast (show 0<B n by have := w.base; omega)
  have dB : (B n:ℝ)≤d := (base_degree w).trans data.lowerD
  have d0 : 0≤d := bP.le.trans dB
  have br : (2*(R n:ℝ))^2≤(B n:ℝ) := by
    have z : 4*(R n)^2≤B n := by have := w.rank; omega
    push_cast at *
    exact_mod_cast (by nlinarith only [z] : (2*R n)^2≤B n)
  have ct (i) := type_rounding (B n) w.base (u i)
    ((one_div_le_one_div_of_le (sq_pos_of_pos (by have:=w.positiveR; positivity)) br).trans (data.typeLo i))
    (data.typeHi i)
  have weak (i) : 2*v i≤1 ↔ 2*u i≤1 := by
    have t := (ct i).2.2.1
    exact_mod_cast t
  have DD := degree_rounding (B n) w.base d dB
  change d≤(D:ℝ) ∧ (D:ℝ)≤d*(1+3/(B n:ℝ)) at DD
  refine ⟨⟨w.base,w.logScale,rankPos,data.rank.trans w.rank,data.fixed,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i j ij
    exact Nat.le_floor (data.codegree i j ij)
  · have q := Nat.floor_le (by positivity : 0≤(n:ℝ)^(1/4:ℝ))
    have e : ((codeCap n : ℕ):ℝ)≤(B n:ℝ)^25001 := q.trans (fractional_cap w 4 25001 (by decide) (by decide))
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_natCast]
    exact e.trans_eq (scale_cast (B n) 25001).symm
  · have z := ((lower_degree w).trans data.lowerD).trans DD.1
    apply (Rat.cast_le (K:=ℝ)).mp
    exact (scale_cast (B n) 98000).trans_le z
  · have b8 : (8:ℝ)≤B n := by exact_mod_cast (show 8≤B n from
        (show 8≤(2:ℕ)^3 by decide).trans ((Nat.pow_le_pow_right (by decide) (by decide)).trans w.huge))
    have three : 3/(B n:ℝ)≤1 := (div_le_iff₀ bP).2 (by linarith only [b8])
    have dmax : (D:ℝ)≤4*(n:ℝ) := DD.2.trans
      ((mul_le_mul_of_nonneg_left (show 1+3/(B n:ℝ)≤2 by linarith only [three]) d0).trans
      (by linarith only [data.upperD]))
    have h := mul_le_mul_of_nonneg_left
      (by exact_mod_cast w.comparable : (n:ℝ)≤(B n:ℝ)^100001) (by norm_num : (0:ℝ)≤4)
    have hh := mul_le_mul_of_nonneg_right (show (4:ℝ)≤B n by linarith only [b8]) (by positivity : 0≤(B n:ℝ)^100001)
    have bound := (dmax.trans h).trans hh
    rw [mul_comm (B n:ℝ),←pow_succ] at bound
    apply (Rat.cast_le (K:=ℝ)).mp
    exact bound.trans_eq (scale_cast (B n) 100002).symm
  · intro i
    constructor
    · apply (Rat.cast_le (K:=ℝ)).mp
      simpa [NibbleScale.scale,one_div] using (ct i).1
    · exact_mod_cast (ct i).2.1
  · apply (Rat.cast_le (K:=ℝ)).mp
    have z := (weak_mass (canonicalSlots G k) u v weak (fun i=>(ct i).2.2.2.1)).trans data.weak
    simpa using z
  · rw [strong_count (canonicalSlots G k) u v weak]
    exact data.strong
  · intro y
    apply (Rat.cast_le (K:=ℝ)).mp
    have z := mul_le_mul_of_nonneg_right (ct (G.vertexType y)).2.2.2.2 d0
    have inc : 0≤(v (G.vertexType y):ℝ) := (by positivity : (0:ℝ)≤1/B n).trans (ct _).1
    have mg := mul_le_mul_of_nonneg_right (Nat.le_ceil d) (by positivity : (0:ℝ)≤1+1/(B n:ℝ))
    have mm := mul_le_mul_of_nonneg_left mg inc
    rw [Rat.cast_mul,Rat.cast_natCast]
    change (G.degree y:ℝ)≤ (v (G.vertexType y):ℝ)*(D:ℝ)
    rw [show (D:ℝ)=(⌈d⌉₊:ℝ)*(1+1/(B n:ℝ)) by simp [D,roundDegree]]
    have dz := (data.degree y).trans z
    apply le_trans _ mm
    simpa only [v,mul_assoc,mul_comm (1+1/(B n:ℝ)) d] using dz


private theorem scale_cast_neg (b k : ℕ) :
    ((NibbleScale.scale b (-(k:ℤ)) : ℚ):ℝ)=((b:ℝ)^k)⁻¹ := by
  simp [NibbleScale.scale,zpow_neg]

/-- The absolute constant one suffices to transport the dyadic
relative error B^(-51000) to the original n^(-1/2). -/
theorem Window.relative_error {n : ℕ} (w : Window n) :
    (NibbleScale.scale (B n) (-51000) : ℝ) ≤ (n:ℝ)^(-(1/2):ℝ) := by
  have bp : (0:ℝ)< B n := by exact_mod_cast (show 0<B n by have := w.base; omega)
  have np : (0:ℝ)<n := by
    by_contra! hz
    have zn : n=0 := by exact_mod_cast (le_antisymm hz (by positivity))
    have h := w.lower
    rw [zn,x, Nat.cast_zero,Real.zero_rpow (by norm_num : (1/100000:ℝ)≠0)] at h
    rw [zn] at bp
    exact (lt_irrefl _ (bp.trans_le h))
  have root := fractional_cap w 2 51000 (by decide) (by decide)
  rw [Real.rpow_neg np.le]
  have q : ((NibbleScale.scale (B n) (-51000) : ℚ):ℝ) = ((B n:ℝ)^51000)⁻¹ := scale_cast_neg (B n) 51000
  rw [q]
  exact inv_anti₀ (Real.rpow_pos_of_pos np _) root

/-- The deterministic intensity is computed from the list of vertex types,
not their incidences or the number of vertices and edges. -/
noncomputable def paperIntensity {I : Type} (n : ℕ) (slots : List I) (u : I→ℝ) (d : ℝ) : ℚ :=
  let b := 1/(B n:ℚ)
  NibbleSchedule.intensity slots (fun i => roundType (B n) (u i))
    (b^4) (b^5000) (roundDegree (B n) d) (numberOfRounds (B n))

theorem intensity_original {n : ℕ} (w : Window n) {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ}
    {d : ℝ} {u : G.VertexType→ℝ} (data : Data n G k d u) :
    let S := (paperIntensity n (canonicalSlots G k) u d : ℝ)
    1-12*(n:ℝ)^(-(1/100000):ℝ) ≤ d*S ∧ d*S ≤ 1-2*(n:ℝ)^(-(1/100000):ℝ) := by
  let v := fun i=>roundType (B n) (u i)
  let D := roundDegree (B n) d
  let S := paperIntensity n (canonicalSlots G k) u d
  let b := 1/(B n:ℝ)
  have bp : (0:ℝ)<B n := by exact_mod_cast (show 0<B n by have := w.base; omega)
  have b0 : 0<b := by dsimp [b]; positivity
  have b8 : 8≤B n := (show 8≤(2:ℕ)^3 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by decide)).trans w.huge)
  have bsmall : 3*b < 1 := by
    dsimp [b]
    have bn : (8:ℝ)≤B n := by exact_mod_cast b8
    rw [mul_one_div,div_lt_iff₀ bp]
    linarith only [bn]
  have dB := (base_degree w).trans data.lowerD
  have dpos : 0<d := bp.trans_le dB
  have de := degree_rounding (B n) w.base d dB
  change d≤(D:ℝ) ∧ (D:ℝ)≤d*(1+3/(B n:ℝ)) at de
  have Dp : 0<D := by exact_mod_cast dpos.trans_le de.1
  have caps (i) : 0≤v i ∧ v i≤1 := by
    have br : (2*(R n:ℝ))^2≤(B n:ℝ) := by
      exact_mod_cast (by have := w.rank; nlinarith only [this] : (2*R n)^2≤B n)
    have ct := type_rounding (B n) w.base (u i)
      ((one_div_le_one_div_of_le (sq_pos_of_pos (by have:=w.positiveR; positivity)) br).trans (data.typeLo i))
      (data.typeHi i)
    have positive : (0:ℝ)≤roundType (B n) (u i) := (by positivity : (0:ℝ)≤1/B n).trans ct.1
    exact ⟨by exact_mod_cast positive,by exact_mod_cast ct.2.1⟩
  have iv := rational_intensity_bound (canonicalSlots G k) v (B n) D w.base (data.rank.trans w.rank) Dp caps
  change 1-3*(1/(B n:ℚ))≤D*S ∧ D*S≤1-2*(1/(B n:ℚ)) at iv
  have a : 1-3*b≤(D:ℝ)*(S:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr iv.1
    push_cast at h
    exact h
  have c : (D:ℝ)*(S:ℝ)≤1-2*b := by
    have h := (Rat.cast_le (K:=ℝ)).mpr iv.2
    push_cast at h
    exact h
  have ds0 : 0<(D:ℝ)*(S:ℝ) := by linarith only [a,bsmall]
  have sp : 0≤(S:ℝ) := ((mul_pos_iff_of_pos_left (dpos.trans_le de.1)).1 ds0).le
  have dScmp := mul_le_mul_of_nonneg_right de.1 sp
  have dSu := dScmp.trans c
  have coord : d*(S:ℝ)≤1 := by linarith only [dSu,b0]
  have dSl := mul_le_mul_of_nonneg_right de.2 sp
  have extra := mul_le_mul_of_nonneg_right coord (show 0≤3*b by positivity)
  have rr : 1-6*b≤d*(S:ℝ) := by
    dsimp [b] at a dSl extra ⊢
    simp only [div_eq_mul_inv,one_mul] at a dSl extra ⊢
    nlinarith only [a,dSl,extra]
  have xx : 0<x n := bp.trans_le w.lower
  have lo : 1/(x n)≤b := one_div_le_one_div_of_le bp w.lower
  have hi : b≤2/(x n) := by
    apply (div_le_div_iff₀ bp xx).2
    linarith only [w.upper]
  rw [Real.rpow_neg (by positivity)]
  change 1-12*(x n)⁻¹ ≤ d*(S:ℝ) ∧ d*(S:ℝ)≤1-2*(x n)⁻¹
  simp only [div_eq_mul_inv,one_mul] at lo hi
  constructor <;> linarith only [rr,dSu,lo,hi]

/-- Valid Bernoulli parameter, including when no type slots occur. -/
theorem intensity_valid {n : ℕ} (w : Window n) {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ}
    {d : ℝ} {u : G.VertexType→ℝ} (data : Data n G k d u) :
    let S := paperIntensity n (canonicalSlots G k) u d
    0≤S ∧ S≤1 := by
  let S := paperIntensity n (canonicalSlots G k) u d
  obtain ⟨l,r⟩ := intensity_original w data
  change 1-12*(n:ℝ)^(-(1/100000):ℝ) ≤ d*(S:ℝ) at l
  change d*(S:ℝ) ≤ 1-2*(n:ℝ)^(-(1/100000):ℝ) at r
  rw [Real.rpow_neg (by positivity)] at l r
  change 1-12*(x n)⁻¹ ≤ d*(S:ℝ) at l
  change d*(S:ℝ) ≤ 1-2*(x n)⁻¹ at r
  have b16 : 16≤B n := (show 16≤(2:ℕ)^4 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by decide)).trans w.huge)
  have b : (16:ℝ)≤B n := by exact_mod_cast b16
  have big := b.trans w.lower
  have xp : 0<x n := lt_of_lt_of_le (by norm_num) big
  have unit : 12*(x n)⁻¹≤1 := by
    rw [←div_eq_mul_inv,div_le_iff₀ xp]
    linarith only [big]
  have dB := (base_degree w).trans data.lowerD
  have dp : 0<d := by linarith only [dB,b]
  have s0 : 0≤(S:ℝ) := (mul_nonneg_iff_of_pos_left dp).1 (by linarith only [l,unit])
  have d1 : 1≤d := by linarith only [b,dB]
  have one := mul_le_mul_of_nonneg_right d1 s0
  have s1 : (S:ℝ)≤1 := by linarith only [one,r,inv_nonneg.mpr xp.le]
  exact ⟨by exact_mod_cast s0,by exact_mod_cast s1⟩

end NoFourCircle.PaperScale
