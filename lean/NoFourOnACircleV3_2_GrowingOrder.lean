import NoFourOnACircleV3_2_PaperSignedLaw
import NoFourOnACircleV3_1_Bandwidth

/-! # Growing-order Section 3 substitution at the Section 5 cutoff -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open Filter TwoColourPopulation PaperScale FixedOrder BandwidthImplementation
open scoped BigOperators
noncomputable section

private theorem compress (n h v k : ℕ) (H : ℝ) (hp : 100≤H) (hw : h≤68) (vw : v≤k) :
    envelope n H (h+3*v)*((((h+3*v+2:ℕ):ℝ)^2)^v) ≤
      (n:ℝ)^(-(2/5):ℝ)*Real.exp (9110*((k:ℝ)+1)*Real.log ((H+2)*((k:ℝ)+2))) := by
  let t:=h+3*v
  let V:=(H+2)*((k:ℝ)+2)
  have hr : (h:ℝ)≤68 := by exact_mod_cast hw
  have vr : (v:ℝ)≤k := by exact_mod_cast vw
  have k0 : 0≤(k:ℝ) := Nat.cast_nonneg _
  have dim : (t:ℝ)=(h:ℝ)+3*(v:ℝ) := by simp [t]
  have Vbig : (t:ℝ)+2≤V := by
    dsimp only [V]
    nlinarith only [dim,hr,vr,hp,k0,mul_nonneg (show 0≤H-100 by linarith only [hp]) k0]
  have vp : 1≤V := by linarith only [Vbig,Nat.cast_nonneg (α:=ℝ) t]
  have Hle : H+2≤V := by
    dsimp only [V];nlinarith only [hp,k0,mul_nonneg (show 0≤H+2 by linarith only [hp]) k0]
  have lhslog : Real.log ((H+2)*((t:ℝ)+2)) ≤ 2*Real.log V := by
    have l:=Real.log_le_log (by positivity : 0<(H+2)*((t:ℝ)+2))
      (mul_le_mul Hle Vbig (by positivity) (zero_le_one.trans vp))
    have v0 : V≠0 := by linarith only [vp]
    have split : Real.log (V*V)=Real.log V+Real.log V := Real.log_mul v0 v0
    rw [split] at l
    linarith only [l]
  have exponent : (66*((t:ℝ)+1))*2+2*(v:ℝ)≤9110*((k:ℝ)+1) := by
    linarith only [dim,hr,vr,k0]
  have logpos:=Real.log_nonneg vp
  have comb : 66*((t:ℝ)+1)*Real.log ((H+2)*((t:ℝ)+2))+(2*(v:ℝ))*Real.log V≤
      9110*((k:ℝ)+1)*Real.log V := by
    have e:=mul_le_mul_of_nonneg_right exponent logpos
    have h' :=mul_le_mul_of_nonneg_left lhslog (show 0≤66*((t:ℝ)+1) by positivity)
    linarith only [e,h']
  have pay : (((t:ℝ)+2)^2)^v≤Real.exp ((2*(v:ℝ))*Real.log V) := by
    apply (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) Vbig 2) _).trans_eq
    rw [←pow_mul]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Real.exp_log (lt_of_lt_of_le zero_lt_one vp)] using
      (Real.exp_nat_mul (Real.log V) (2*v)).symm
  change ((n:ℝ)^(-(2/5):ℝ)*Real.exp (66*((t:ℝ)+1)*Real.log ((H+2)*((t:ℝ)+2))))*_ ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have pay':=mul_le_mul_of_nonneg_left pay (Real.exp_pos (66*((t:ℝ)+1)*Real.log ((H+2)*((t:ℝ)+2)))).le
  rw [←Real.exp_add] at pay'
  simpa only [t,V,Nat.cast_add,Nat.cast_ofNat] using pay'.trans (Real.exp_le_exp.mpr comb)

def truncationOrder (n : ℕ) := ⌊Real.sqrt (Real.log (n:ℝ)/Real.log (Real.log (n:ℝ)))⌋₊

/-- At the manuscript's increasing order one experiment controls every
choice of ordinary tests and every signed initial polynomial of degree
at most 68. The bound concerns evaluation of the true pinned-kernel sum. -/
theorem growing_signed_transfer : ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∃ E : Construction c n, ∀(heavy : ThirdLayer.Site→ThirdLayer.Site→Bool)
      (P : Poly) (h : ℕ) (J : List Test), bounded P h → h≤68 → J.length≤truncationOrder n →
      (∀t∈J,((TwoAxisRoots.grid n).filter (fun u=>u≠t.root ∧ aligned t.dir t.root u=true)).card≤n) →
      let T:=asExperiment E
      let F:=fixedOrder (TwoAxisRoots.grid n) heavy P J
      ((|(∑i∈T.atoms,T.law.mass i*eval (T.first i) (T.second i) F)-predicted F (leading n E.α E.β E.H)|:ℚ):ℝ) ≤
        (realWidth c n)^(-20:ℝ)*(cost P n:ℝ) := by
  obtain ⟨c,cp,rate⟩:=ExponentialBandwidth.paper_bandwidth 9110 0 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c,cp,?_⟩
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [rate 68,paper_signed_order cp,lg.eventually_ge_atTop 10000000] with n decay sets huge
  obtain ⟨E,law⟩:=sets
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at huge
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [huge]
  have h100 : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  let k:=truncationOrder n
  let H:=realWidth c n
  change 1≤k ∧ 68+3*k≤R n ∧ _+_≤H^(-20:ℝ) at decay
  have z : 0≤(9110:ℝ)*H^(0:ℝ)*1^k/(k.factorial:ℝ) := by rw [Real.rpow_zero];positivity
  have balance : (n:ℝ)^(-(2/5):ℝ)*Real.exp (9110*((k:ℝ)+1)*Real.log ((H+2)*((k:ℝ)+2)))≤H^(-20:ℝ) :=
    (le_add_of_nonneg_right z).trans decay.2.2
  refine ⟨E,?_⟩
  intro heavy P h J size short lim regions
  have tcap : h+3*J.length≤R n := (show h+3*J.length≤68+3*k by omega).trans decay.2.1
  have main:=law heavy P h J size tcap regions
  have a:=compress n h J.length k E.H h100 short lim
  have liftH:=E.bandwidth.2
  change (E.H:ℝ)≤H at liftH
  have lh:=Real.log_le_log (show 0<((E.H:ℝ)+2)*((k:ℝ)+2) by positivity)
    (mul_le_mul_of_nonneg_right (by linarith only [liftH] : (E.H:ℝ)+2≤H+2) (by positivity : 0≤(k:ℝ)+2))
  have expE:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left lh (show 0≤9110*((k:ℝ)+1) by positivity))
  have b:=(a.trans (mul_le_mul_of_nonneg_left expE (Real.rpow_nonneg (Nat.cast_nonneg n) _))).trans balance
  have cost0 : (0:ℝ)≤(cost P n:ℝ) := by
    apply (Rat.cast_nonneg (K:=ℝ)).mpr
    unfold cost;apply List.sum_nonneg;intro x hx;obtain ⟨t,_,rfl⟩:=List.mem_map.mp hx;positivity
  apply main.trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right b cost0

end
end NoFourCircle.ThirdLayer.PopulationTransfer
