import NoFourOnACircleV3_2_ClippingProbability
import NoFourOnACircleV3_2_SamplerScalars
import NoFourOnACircleV3_2_PolynomialRate
import NoFourOnACircleV3_2_PosteriorRate
namespace NoFourCircle.PaperPattern
open FirstLineGraph FirstDirections FirstSource PaperScale SecondGraph SecondGeometry JointPattern.Grid
open RowConditional RootTestGeometry RootTestVariance OldHistoryClipping Rejection

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

private theorem combine {u e j k g D : ℝ} (au : u≤D) (ee : e≤D) (ij : j≤D) (ck : k≤D) (gg : g≤D) :
    2*u+e+2*(j+(k+g))≤D*9 := by linarith only [au,ee,ij,ck,gg]

/-- The entire numerical budget, in rational sampler notation. The coefficient
66 is uniform in all compatible patterns of order at most R. -/
theorem error_envelope {n : ℕ} (w : Window n) (hn : 1≤n) (I Y : List GridPoint)
    (ni : I.Nodup) (ny : Y.Nodup) (μ ε H σ prior : ℚ)
    (mp : 0<μ) (small : (n:ℚ)*μ≤1) (hp : 2<H) (rH : (R n:ℝ)≤(H:ℝ))
    (ep : 0≤ε) (eup : (ε:ℝ)≤(n:ℝ)^(-(1/2):ℝ)) (sl : (n:ℝ)^(-(1/20):ℝ)≤(σ:ℝ))
    (pbound : μ^I.length≤2*prior) (_dim : I.length+Y.length≤R n) :
    let r:=R n
    let t:=I.length+Y.length
    let ds:=dirs r
    let cap:=5*r+100
    let a:=ε+(4*Y.length:ℕ)*((3*(cap*(ds.toFinset.card+1+1):ℕ):ℚ)+1)*H*μ
    let κ:=clippingCost n r Y.length I.length H ε (gapAt n σ)
    let g:=allowance n (Pools.resources ds.toFinset r n) (Pools.axes ds.toFinset r n) I.toFinset Y.toFinset μ
    let loss:=1/(n:ℚ)+(κ+g/prior)
    ((((W H)^Y.length*(2*a+ε+2*loss)):ℚ):ℝ) ≤
      (n:ℝ)^(-(2/5):ℝ)*Real.exp (66*((t:ℝ)+1)*Real.log (((H:ℝ)+2)*((t:ℝ)+2))) := by
  classical
  let r:=R n
  let t:=I.length+Y.length
  let V:=((H:ℝ)+2)*((t:ℝ)+2)
  let ds:=dirs r
  let m := (inventory r).length
  let cap:=5*r+100
  let a:=ε+(4*Y.length:ℕ)*((3*(cap*(ds.toFinset.card+1+1):ℕ):ℚ)+1)*H*μ
  let κ:=clippingCost n r Y.length I.length H ε (gapAt n σ)
  let g:=allowance n (Pools.resources ds.toFinset r n) (Pools.axes ds.toFinset r n) I.toFinset Y.toFinset μ
  let E:=(n:ℝ)^(-(2/5):ℝ)
  have ni':=List.toFinset_card_of_nodup ni
  have ny':=List.toFinset_card_of_nodup ny
  have n1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have e0 : 0≤E := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hh : 2<(H:ℝ) := by exact_mod_cast hp
  have dim0 : (0:ℝ)≤t := Nat.cast_nonneg _
  have i0 : (0:ℝ)≤I.length := Nat.cast_nonneg _
  have q0 : (0:ℝ)≤Y.length := Nat.cast_nonneg _
  have td : (t:ℝ)=I.length+Y.length := by simp [t]
  have V8 : 8≤V := by dsimp only [V];nlinarith only [hh,dim0,mul_nonneg (show 0≤(H:ℝ)+2 by linarith only [hh]) dim0]
  have tV : (t:ℝ)+2≤V := by dsimp only [V];nlinarith only [hh,dim0,mul_nonneg (show 0≤(H:ℝ)+1 by linarith only [hh]) dim0]
  have HV : (H:ℝ)≤V := by dsimp only [V];nlinarith only [hh,dim0,mul_nonneg (show 0≤(H:ℝ)+2 by linarith only [hh]) dim0]
  have RV : (r:ℝ)≤V := rH.trans HV
  have IV : (I.length:ℝ)+2≤V := by linarith only [td,tV,q0]
  have QV : (Y.length:ℝ)≤V := by linarith only [td,tV,i0]
  have rpos : (0:ℝ)<r := by dsimp [r];exact_mod_cast w.positiveR
  have msize : m=(FirstDirections.heavy r).card := Finset.length_toList _
  have mcap : (m:ℝ)≤100*(r:ℝ)^2 := by rw [msize];exact_mod_cast heavy_rank r w.positiveR
  have dlen : ds.length=m := List.length_map ..
  have dc : ds.toFinset.card≤m := (List.toFinset_card_le ds).trans_eq dlen
  have ccap : (cap:ℝ)≤5*(r:ℝ)+100 := by simp [cap]
  have realE:= (Rat.cast_nonneg (K:=ℝ)).mpr ep
  have κe := clipping_budget_real (n:ℝ) (H:ℝ) (m:ℝ) (r:ℝ) I.length Y.length (σ:ℝ) (ε:ℝ) V n1 hh rpos
    (Nat.cast_nonneg _) i0 q0 ⟨realE,eup⟩ sl V8 RV HV mcap IV QV
  have κrate : (κ:ℝ)≤E*V^60 := by
    simpa only [κ,clippingCost,varianceBudget,gapAt,dlen,ds,dirs,List.length_map,m,r,E,
      Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Rat.cast_natCast,Rat.cast_div,Rat.cast_mul,
      Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using κe
  have hreal : 0≤(H:ℝ) := le_of_lt ((by norm_num : (0:ℝ)<2).trans hh)
  have mreal : 0≤(μ:ℝ) := (Rat.cast_nonneg (K:=ℝ)).mpr mp.le
  have sreal : (n:ℝ)*(μ:ℝ)≤1 := by simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_one] using ((Rat.cast_le (K:=ℝ)).mpr small)
  have cardreal : (ds.toFinset.card:ℝ)≤(m:ℝ) := Nat.cast_le.mpr dc
  have cardzero : (0:ℝ)≤ds.toFinset.card := Nat.cast_nonneg _
  have capzero : (0:ℝ)≤cap := Nat.cast_nonneg _
  have aq:=kernel_budget_real (n:ℝ) (H:ℝ) (r:ℝ) (ds.toFinset.card:ℝ) (Y.length:ℝ) (cap:ℝ) (ε:ℝ) (μ:ℝ) V
    n1 hreal rpos.le cardzero q0 capzero mreal sreal eup V8 RV HV QV (cardreal.trans mcap) ccap
  have arate : (a:ℝ)≤E*V^20 := by
    simpa only [a,E,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Rat.cast_natCast,Rat.cast_mul,
      Rat.cast_add,Rat.cast_one,Rat.cast_ofNat] using aq
  let A : ℚ := (26244*3^40:ℚ)*(r:ℚ)^6/(n:ℚ)^2+
      (2*Y.length+2*(Y.length:ℚ)^2*(2*I.length+81*(r:ℚ)^3))/(n:ℚ)
  have A0 : 0≤A := by dsimp [A];positivity
  have gb:=allowance_rate ds.toFinset I.toFinset Y.toFinset μ hn w.positiveR (fun _ hd=>dirs_small hd) mp.le small
  rw [ni',ny'] at gb
  have pp : 0 < prior := by have:=pow_pos mp I.length;linarith only [this,pbound]
  have posterior : g/prior≤2*A := by
    apply (div_le_iff₀ pp).mpr
    exact gb.trans ((mul_le_mul_of_nonneg_right pbound A0).trans_eq (by ring))
  have iV : (I.length:ℝ)≤V := by linarith only [IV]
  have J:=geometry_budget_real (n:ℝ) r I.length Y.length V n1 rpos.le i0 q0 V8 RV iV QV
  have geom : ((g/prior:ℚ):ℝ)≤E*V^45 := by
    refine ((Rat.cast_le (K:=ℝ)).mpr posterior).trans ?_
    simpa only [A,E,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow] using J
  have inv := (reciprocal_rate n1).1
  have ee:=eup.trans (reciprocal_rate n1).2
  have base : 1≤V := by linarith only [V8]
  have x1:=mul_le_mul_of_nonneg_left (one_le_pow₀ base (n:=60)) e0
  have x2:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base (by decide : 20≤60)) e0
  have x3:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base (by decide : 45≤60)) e0
  have eight : (9:ℝ)≤V^2 := by nlinarith only [V8,sq_nonneg (V-8)]
  have ext : E≤E*V^60 := (mul_one E).symm.le.trans x1
  have cost : 2*(a:ℝ)+(ε:ℝ)+2*(1/(n:ℝ)+((κ:ℝ)+((g/prior:ℚ):ℝ)))≤E*V^62 := by
    have step:=combine (arate.trans x2) (ee.trans ext) (inv.trans ext) κrate (geom.trans x3)
    apply step.trans
    calc
      E*V^60*9 ≤ E*V^60*(V^2) := mul_le_mul_of_nonneg_left eight (mul_nonneg e0 (pow_nonneg (zero_le_one.trans base) _))
      _ = E*V^62 := by rw [mul_assoc,←pow_add]
  change (((W H)^Y.length*(2*a+ε+2*(1/(n:ℚ)+(κ+g/prior))) : ℚ) : ℝ) ≤ _
  simp only [Rat.cast_pow,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Rat.cast_ofNat]
  have out:=paper_error_shape (n:ℝ) (H:ℝ) t Y.length 62 (Nat.cast_nonneg _) hh (by dsimp [t];omega)
  norm_num only [Nat.cast_ofNat,show (4:ℝ)+62=66 by norm_num] at out
  apply le_trans _ out
  have wp : 0≤(((1+(H:ℝ))^4)^Y.length) := by positivity
  simpa only [W,Rat.cast_pow,Rat.cast_add,Rat.cast_one,Rat.cast_div] using mul_le_mul_of_nonneg_left cost wp

end NoFourCircle.PaperPattern
