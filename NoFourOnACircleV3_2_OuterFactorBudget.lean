import NoFourOnACircleV3_2_AllOuterComparison
import NoFourOnACircleV3_2_OuterRootWeight

/-! # Growing-order cost of the geometric exceptional tables -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale FrozenLine FrozenLine.Local SquareReference SecondGraph
noncomputable section
set_option maxRecDepth 8192
set_option exponentiation.threshold 12000

private structure Cap (v x : ℝ) (i : ℕ) : Prop where
  non : 0≤x
  le : x≤v^i

private theorem Cap.raise {v x i j} (h : Cap v x i) (v1 : 1≤v) (ij : i≤j) : Cap v x j :=
  ⟨h.non,h.le.trans (pow_le_pow_right₀ v1 ij)⟩

private theorem Cap.times {v x y i j} (v0 : 0≤v) (a : Cap v x i) (b : Cap v y j) :
    Cap v (x*y) (i+j) :=
  ⟨mul_nonneg a.non b.non,(mul_le_mul a.le b.le b.non (pow_nonneg v0 _)).trans_eq (pow_add ..).symm⟩

private theorem Cap.plus {v x y i j} (v2 : 2≤v) (a : Cap v x i) (b : Cap v y j) : Cap v (x+y) (max i j+1) :=by
  have v1 : 1≤v:=by linarith only [v2]
  let m:=max i j
  have A:=(a.raise v1 (le_max_left i j)).le
  have B:=(b.raise v1 (le_max_right i j)).le
  have C:=mul_le_mul_of_nonneg_left v2 (pow_nonneg (by linarith only [v2] : 0≤v) m)
  exact ⟨add_nonneg a.non b.non,by rw [pow_succ];dsimp [m] at C;linarith only [A,B,C]⟩

private theorem Cap.power {v x i} (a : Cap v x i) (j : ℕ) : Cap v (x^j) (i*j) :=
  ⟨pow_nonneg a.non _,(pow_le_pow_left₀ a.non a.le _).trans_eq (pow_mul ..).symm⟩

private theorem Cap.unit {v x : ℝ} (x0 : 0≤x) (xv : x≤v) : Cap v x 1:=⟨x0,by simpa only [pow_one] using xv⟩

def movingFactor (H : ℚ) (m s L : ℕ) : ℚ :=
  ((m+L:ℕ):ℚ)*(actualRate H m s+referenceRate H m)

private theorem cost_power (H : ℚ) (m s d q t : ℕ) {V : ℝ} (v100 : 100≤V) (h100 : 100≤H) (Hup : (H:ℝ)+2≤V)
    (mt : m≤t) (st : s≤t) (qt : q≤t) (tl : (t:ℝ)+2≤V) (dl : (d:ℝ)≤V^3) :
    Cap V (extraCost H m s d q:ℝ) (12*t+60) ∧ Cap V (dirtyFactor H m s d:ℝ) (12*t+60) ∧
    ∀L≤16*(m+1)^4*(s+2)^4,Cap V (movingFactor H m s L:ℝ) (12*t+60) :=by
  let cap {x : ℝ} (a : 0≤x) (b : x≤V) :=Cap.unit a b
  have v0 : 0≤V:=by linarith only [v100]
  have v1 : 1≤V:=by linarith only [v100]
  have v2 : 2≤V:=by linarith only [v100]
  have nr {i : ℕ} (it : i≤t) : Cap V (i:ℝ) 1:=by
    have e : (i:ℝ)≤t:=by exact_mod_cast it
    exact cap (Nat.cast_nonneg _) (by linarith only [tl,e])
  have hr : 0≤(H:ℝ):=by exact_mod_cast (show 0≤H by linarith only [h100])
  have hc:=cap hr (by linarith only [Hup] : (H:ℝ)≤V)
  have hc1:=cap (by positivity : 0≤1+(H:ℝ)) (by linarith only [Hup] : 1+(H:ℝ)≤V)
  have hq:=nr qt
  have hm:=nr mt
  have hs:=nr st
  have hd : Cap V (d:ℝ) 3:=⟨Nat.cast_nonneg _,dl⟩
  have C1:=cap (by norm_num : (0:ℝ)≤1) v1
  have C2:=cap (by norm_num : (0:ℝ)≤2) v2
  have C4:=cap (by norm_num : (0:ℝ)≤4) (by linarith only [v100] : (4:ℝ)≤V)
  have C16:=cap (by norm_num : (0:ℝ)≤16) (by linarith only [v100] : (16:ℝ)≤V)
  have C25:=cap (by norm_num : (0:ℝ)≤25) (by linarith only [v100] : (25:ℝ)≤V)
  have fam : Cap V ((m+familyCount m s d:ℕ):ℝ) 16 := by
    unfold familyCount;push_cast
    exact (hm.plus v2 ((((hm.power 2).plus v2 (hm.times v0 (hs.times v0 hd))).plus v2 ((hm.power 2).times v0 hd)).plus v2
      ((hm.power 2).times v0 (C16.times v0 ((C1.plus v2 hs).power 4))))).raise v1 (by decide)
  have actual : Cap V (actualRate H m s:ℝ) (7*t+22):=by
    unfold actualRate W;push_cast
    exact (((C4.power m).times v0 C4).times v0 ((C2.times v0 (hc1.power 4)).power (s+4))).raise v1 (by omega)
  have ref : Cap V (referenceRate H m:ℝ) (3*t):=by
    unfold referenceRate;push_cast
    exact ((C25.power m).times v0 ((C4.times v0 hc).power m)).raise v1 (by omega)
  have geom:=fam.times v0 (actual.plus v2 ref)
  have more:=((hm.power 2).times v0 hq).times v0 ((C4.times v0 hc).power m)
  constructor
  · unfold extraCost;push_cast only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat]
    exact (geom.plus v2 more).raise v1 (by omega)
  · refine ⟨?_,?_⟩
    · unfold dirtyFactor;push_cast only [Rat.cast_add,Rat.cast_mul]
      exact geom.raise v1 (by omega)
    · intro L small
      have ml : (m:ℝ)≤t:=by exact_mod_cast mt
      have sl : (s:ℝ)≤t:=by exact_mod_cast st
      have a:=cap (by positivity : 0≤(m:ℝ)+1) (by linarith only [tl,ml] : (m:ℝ)+1≤V)
      have b:=cap (by positivity : 0≤(s:ℝ)+2) (by linarith only [tl,sl] : (s:ℝ)+2≤V)
      have ell : Cap V (L:ℝ) 9:=⟨Nat.cast_nonneg _,(show (L:ℝ)≤16*((m:ℝ)+1)^4*((s:ℝ)+2)^4 by exact_mod_cast small).trans
        (((C16.times v0 (a.power 4)).times v0 (b.power 4)).le)⟩
      unfold movingFactor;push_cast only [Rat.cast_add,Rat.cast_mul,Nat.cast_add]
      exact ((hm.plus v2 ell).times v0 (actual.plus v2 ref)).raise v1 (by omega)

/-- The full price of every selector subset through order k, the two physical
compensation weights, the present labels and all exceptional complete tables.
The upper bandwidth is the prescribed real number and the physical sampler
may use any smaller rational one. -/
theorem absorb_outer_moving (n k m s d q j L : ℕ) (H : ℚ) (G : ℝ)
    (hn : 1≤n) (hh : (100:ℝ)≤H) (up : (H:ℝ)≤G) (dirs : (d:ℝ)≤100*(H:ℝ)^2)
    (dim : 2*m+2*q≤68+4*k) (ss : s≤2*m) (jj : j≤k) (moving : L≤16*(m+1)^4*(s+2)^4) :
    (((k:ℝ)+1)*(4*(d:ℝ)+1)^k)*(outerRootCap H:ℝ)*2^j*(outerFactor n H m s d q+(movingFactor H m s L:ℝ)/n) ≤
    (n:ℝ)^(-(2/5):ℝ)*Real.exp (20000*((k:ℝ)+1)*Real.log ((G+2)*((k:ℝ)+2))) :=by
  let t:=68+4*k
  let V:=(G+2)*((k:ℝ)+2)
  have k0 :=Nat.cast_nonneg (α:=ℝ) k
  have hp : 0≤(H:ℝ):=by linarith only [hh]
  have hq : (100:ℚ)≤H:=by exact_mod_cast hh
  have Vl : (H:ℝ)+2≤V:=by dsimp [V];nlinarith only [up,hh,k0,mul_nonneg (by linarith only [hh,up] : 0≤G) k0]
  have tl : (t:ℝ)+2≤V:=by
    dsimp [t,V];push_cast
    nlinarith only [up,hh,k0,mul_nonneg (by linarith only [hh,up] : 0≤G-100) k0]
  have tv : (t:ℝ)=68+4*(k:ℝ):=by simp [t]
  have v100 : 100≤V:=by linarith only [hh,Vl]
  have v2 : 2≤V:=by linarith only [v100]
  have v1 : 1≤V:=by linarith only [v100]
  have v0:=zero_le_one.trans v1
  have vp:=zero_lt_one.trans_le v1
  have D : Cap V (d:ℝ) 3:=⟨Nat.cast_nonneg _,dirs.trans ((mul_le_mul v100 (pow_le_pow_left₀ hp (by linarith only [Vl] : (H:ℝ)≤V) 2) (sq_nonneg _) v0).trans_eq (pow_succ' _ 2).symm)⟩
  let make {x : ℝ} (a : 0≤x) (b : x≤V):=Cap.unit a b
  have one:=make (by norm_num : (0:ℝ)≤1) v1
  have two:=make (by norm_num : (0:ℝ)≤2) v2
  have three:=make (by norm_num : (0:ℝ)≤3) (by linarith only [v100] : (3:ℝ)≤V)
  have four:=make (by norm_num : (0:ℝ)≤4) (by linarith only [v100] : (4:ℝ)≤V)
  have nine:=make (by norm_num : (0:ℝ)≤9) (by linarith only [v100] : (9:ℝ)≤V)
  have Hcap:=make hp (by linarith only [Vl] : (H:ℝ)≤V)
  have km:=make (by positivity : 0≤(k:ℝ)+1) (by linarith only [tl,tv,k0] : (k:ℝ)+1≤V)
  have mt : 2*m≤t:=by omega
  have qt : q≤t:=by omega
  have st :=ss.trans mt
  have geo := (cost_power H m s d q t v100 hq Vl (by omega) st qt tl D.le).2.1
  have movingCost := (cost_power H m s d q t v100 hq Vl (by omega) st qt tl D.le).2.2 L moving
  have ex := (cost_power H m (2*m) d q t v100 hq Vl (by omega) mt qt tl D.le).1
  have rootCap : Cap V (outerRootCap H:ℝ) 1044:=by
    unfold outerRootCap;push_cast
    exact ((two.power 512).power 2).times v0 ((nine.times v0 Hcap).power 10)
  let e:=PopulationTransfer.envelope n H t
  have n1 : (1:ℝ)≤n:=by exact_mod_cast hn
  have nx:=zero_lt_one.trans_le n1
  have e0 : 0≤e:=by unfold e PopulationTransfer.envelope;positivity
  have nh : 1/(n:ℝ)≤e:=by
    apply (PaperPattern.reciprocal_rate n1).1.trans
    change _≤(n:ℝ)^(-(2/5):ℝ)*Real.exp _
    apply le_mul_of_one_le_right (Real.rpow_nonneg nx.le _)
    apply Real.one_le_exp
    apply mul_nonneg (by positivity)
    apply Real.log_nonneg
    nlinarith only [hh,Nat.cast_nonneg (α:=ℝ) t,mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) t)]
  have env :=PopulationTransfer.envelope_mono n (H:=(H:ℝ)) (by linarith only [hh]) (show 2*m+2*q≤t from dim)
  let C₀:=((3*(2:ℝ)^q*4^m+(extraCost H m (2*m) d q:ℝ))*4^m+(dirtyFactor H m s d:ℝ))
  have coefficient₀ : Cap V C₀ (14*t+63) :=
    (((((three.times v0 (two.power q)).times v0 (four.power m)).plus v2 ex).times v0 (four.power m)).plus v2 geo).raise v1 (by omega)
  let C:=C₀+(movingFactor H m s L:ℝ)
  have coefficient : Cap V C (14*t+64):=(coefficient₀.plus v2 movingCost).raise v1 (by omega)
  have div (a : ℝ) (a0 : 0≤a) : a/(n:ℝ)≤e*a:=by
    rw [div_eq_mul_one_div,mul_comm];exact mul_le_mul_of_nonneg_right nh a0
  have main₀ : outerFactor n H m s d q≤e*C₀:=by
    unfold outerFactor cleanFactor
    apply le_trans _ (show ((3*(2:ℝ)^q*e*4^m+e*(extraCost H m (2*m) d q:ℝ))*4^m+e*(dirtyFactor H m s d:ℝ))=e*C₀ by dsimp only [C₀];ring).le
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left env (by positivity)) (by positivity)) (div _ ex.non)) (by positivity)) (div _ geo.non)
  have main : outerFactor n H m s d q+(movingFactor H m s L:ℝ)/n≤e*C:=
    (add_le_add main₀ (div _ movingCost.non)).trans_eq (mul_add ..).symm
  let fac:=(((k:ℝ)+1)*(4*(d:ℝ)+1)^k)*(outerRootCap H:ℝ)*2^j
  have pref : Cap V fac (1+5*k+1044+j):=((km.times v0 (((four.times v0 D).plus v2 one).power k)).times v0 rootCap).times v0 (by simpa only [Nat.one_mul] using two.power j)
  let J:=1+5*k+1044+j+(14*t+64)
  have product : Cap V (fac*C) J:=pref.times v0 coefficient
  have pay : V^J=Real.exp ((J:ℝ)*Real.log V):=by simp [Real.exp_nat_mul,Real.exp_log vp]
  have all : fac*(outerFactor n H m s d q+(movingFactor H m s L:ℝ)/n)≤e*Real.exp ((J:ℝ)*Real.log V):=by
    apply (mul_le_mul_of_nonneg_left main pref.non).trans
    rw [←pay,show fac*(e*C)=e*(fac*C) by ring]
    exact mul_le_mul_of_nonneg_left product.le e0
  apply all.trans
  unfold e PopulationTransfer.envelope
  rw [mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg nx.le _)
  apply Real.exp_le_exp.mpr
  have logle:=Real.log_le_log (by positivity : 0<((H:ℝ)+2)*((t:ℝ)+2)) (mul_le_mul Vl tl (by positivity) v0)
  rw [Real.log_mul vp.ne' vp.ne'] at logle
  have z:=mul_le_mul_of_nonneg_left logle (by positivity : 0≤66*((t:ℝ)+1))
  have jr : (j:ℝ)≤k:=by exact_mod_cast jj
  have rate : 66*((t:ℝ)+1)*2+(J:ℝ)≤20000*((k:ℝ)+1):=by
    dsimp only [J];push_cast;linarith only [tv,jr,k0]
  have finish:=mul_le_mul_of_nonneg_right rate (Real.log_nonneg v1)
  change _ ≤ 20000*((k:ℝ)+1)*Real.log V
  linarith only [z,finish]

theorem absorb_outer (n k m s d q j : ℕ) (H : ℚ) (G : ℝ)
    (hn : 1≤n) (hh : (100:ℝ)≤H) (up : (H:ℝ)≤G) (dirs : (d:ℝ)≤100*(H:ℝ)^2)
    (dim : 2*m+2*q≤68+4*k) (ss : s≤2*m) (jj : j≤k) :
    (((k:ℝ)+1)*(4*(d:ℝ)+1)^k)*(outerRootCap H:ℝ)*2^j*outerFactor n H m s d q ≤
    (n:ℝ)^(-(2/5):ℝ)*Real.exp (20000*((k:ℝ)+1)*Real.log ((G+2)*((k:ℝ)+2))) :=by
  have z : 0≤movingFactor H m s 0:=by
    have h : (0:ℚ)≤H:=by exact_mod_cast (show 0≤(H:ℝ) by linarith only [hh])
    unfold movingFactor actualRate referenceRate W;positivity
  have e : 0≤(movingFactor H m s 0:ℝ)/(n:ℝ):=div_nonneg (by exact_mod_cast z) (Nat.cast_nonneg _)
  have K0 : 0≤outerRootCap H:=by unfold outerRootCap;positivity
  apply le_trans _ (absorb_outer_moving n k m s d q j 0 H G hn hh up dirs dim ss jj (Nat.zero_le _))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right e) (by positivity)

end
end NoFourCircle.ThirdLayer.MergedRootLines
