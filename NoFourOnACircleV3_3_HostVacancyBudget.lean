import NoFourOnACircleV3_3_HostFixedMarkVacancies
import NoFourOnACircleV3_3_HostPaperPatternLaw

/-! # Uniform error for the fixed-mark vacancy comparison -/
namespace NoFourCircle.HostProbe
open FirstSource FirstDirections PaperScale SecondGraph TwoColourPopulation ThirdLayer.PopulationTransfer ThirdLayer
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

private theorem geom_poly {H U m b z t V : ℝ} (_h0 : 0≤H) (u0 : 0≤U) (m0 : 0≤m)
    (_b0 : 0≤b) (_z0 : 0≤z) (t0 : 0≤t) (base : 100≤V) (_hh : H≤V) (unit : U≤V^9)
    (rank : 1+m≤V^4) (bc : b≤V) (zc : z≤V^2) (tc : t≤V) :
    4*(b*(t*(2*U+4*(1+m)*U^2))+z*(4*U^3+8*(1+m)*U^4))≤V^45 := by
  have v1 : 1≤V := by linarith only [base]
  have v0:=zero_le_one.trans v1
  have a : 2*U+4*(1+m)*U^2≤V^23 := by
    have p2:=mul_le_mul rank (pow_le_pow_left₀ u0 unit 2) (sq_nonneg _) (pow_nonneg v0 _)
    rw [←pow_mul,←pow_add] at p2
    have order:=pow_le_pow_right₀ v1 (by decide : 9≤22)
    have upper:=mul_le_mul_of_nonneg_right (show 6≤V by linarith only [base]) (pow_nonneg v0 22)
    rw [←pow_succ'] at upper
    change (1+m)*U^2≤V^22 at p2
    change 6*V^22≤V^23 at upper
    linarith only [p2,order,unit,upper]
  have b' : 4*U^3+8*(1+m)*U^4≤V^41 := by
    have p4:=mul_le_mul rank (pow_le_pow_left₀ u0 unit 4) (pow_nonneg u0 _) (pow_nonneg v0 _)
    rw [←pow_mul,←pow_add] at p4
    have p3:=pow_le_pow_left₀ u0 unit 3
    rw [←pow_mul] at p3
    have order:=pow_le_pow_right₀ v1 (by decide : 27≤40)
    have upper:=mul_le_mul_of_nonneg_right (show 12≤V by linarith only [base]) (pow_nonneg v0 40)
    rw [←pow_succ'] at upper
    change (1+m)*U^4≤V^40 at p4
    change U^3≤V^27 at p3
    change 12*V^40≤V^41 at upper
    linarith only [p4,p3,order,upper]
  have sum1 : b*(t*(2*U+4*(1+m)*U^2))≤V^25 := by
    apply (mul_le_mul bc (mul_le_mul tc a (by positivity) v0) (by positivity) v0).trans_eq
    rw [←pow_succ',←pow_succ']
  have sum2 := mul_le_mul zc b' (by positivity : 0≤4*U^3+8*(1+m)*U^4) (sq_nonneg V)
  rw [←pow_add] at sum2
  have o:=pow_le_pow_right₀ v1 (by decide : 25≤43)
  have endp:=mul_le_mul_of_nonneg_right (show 8≤V^2 by nlinarith only [base,sq_nonneg (V-100)]) (pow_nonneg v0 43)
  rw [←pow_add] at endp
  change _≤V^43 at sum2
  change 8*V^43≤V^45 at endp
  linarith only [sum1,sum2,o,endp]

theorem vacancy_error_bound {c n host} (E : HostPopulation.Construction c n host) (I Q : List ThirdLayer.Site) (S : Finset Axis)
    (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1) (hh : (100:ℝ)≤E.H) :
    queryError E I Q S≤3*envelope n E.H (I.length+Q.length+2*S.card) := by
  classical
  let t:=I.length+Q.length
  let j:=t+2*S.card
  let V:=((E.H:ℝ)+2)*((j:ℝ)+2)
  let H:ℝ:=E.H
  let U:ℝ:=2*(1+H)^4
  let D:=(inventory (R n)).toFinset
  let L:=HostProbe.leading n host E.H E.α E.β I Q
  have xp : 1≤(n:ℝ) := by exact_mod_cast E.positive
  have h100 : 100≤H := hh
  have h0 : 0≤H := by linarith only [h100]
  have Vbig : H+2≤V := by
    change H+2≤(H+2)*((j:ℝ)+2)
    nlinarith only [h100,Nat.cast_nonneg (α:=ℝ) j,mul_nonneg h0 (Nat.cast_nonneg (α:=ℝ) j)]
  have hV : H≤V := by linarith only [Vbig]
  have v100:=h100.trans hV
  have v1 : 1≤V := by linarith only [v100]
  have v0:=zero_le_one.trans v1
  have jV : (j:ℝ)≤V := by
    change _≤(H+2)*((j:ℝ)+2)
    nlinarith only [h100,Nat.cast_nonneg (α:=ℝ) j,mul_nonneg h0 (Nat.cast_nonneg (α:=ℝ) j)]
  have tV : (t:ℝ)≤V := (Nat.cast_le.mpr (by dsimp [j];omega : t≤j)).trans jV
  have bV : (S.card:ℝ)≤V := (Nat.cast_le.mpr (by dsimp [j];omega : S.card≤j)).trans jV
  have Dn : D.card≤100*(R n)^2 := by simpa [D,inventory] using FirstDirections.heavy_rank (R n) E.window.positiveR
  have rr : (R n:ℝ)≤V := E.bandwidth.1.trans hV
  have dcap := (show (D.card:ℝ)≤100*(R n:ℝ)^2 by exact_mod_cast Dn).trans
    (mul_le_mul v100 (pow_le_pow_left₀ (Nat.cast_nonneg _) rr 2) (sq_nonneg _) v0)
  rw [←pow_succ'] at dcap
  have dmax : 1+(D.card:ℝ)≤V^4 := by
    have e:=mul_le_mul_of_nonneg_right (show 2≤V by linarith only [v100]) (pow_nonneg v0 3)
    rw [←pow_succ'] at e
    change (D.card:ℝ)≤V^3 at dcap
    change 2*V^3≤V^4 at e
    linarith only [e,dcap,one_le_pow₀ v1 (n:=3)]
  have up : U≤V^9 := by
    change 2*(1+H)^4≤_
    have ho : 1+H≤V^2 := by nlinarith only [hV,v100,sq_nonneg (V-100)]
    apply (mul_le_mul (show 2≤V by linarith only [v100]) (pow_le_pow_left₀ (by linarith only [h0]) ho 4) (by positivity) v0).trans_eq
    rw [←pow_mul,←pow_succ']
  have u0 : 0≤U := by dsimp [U];positivity
  have zc : S.offDiag.card≤S.card^2 := by
    rw [sq,←Finset.card_product]
    apply Finset.card_le_card;intro x hx
    obtain ⟨u,v,_⟩:=Finset.mem_offDiag.mp hx;exact Finset.mem_product.mpr ⟨u,v⟩
  have zV:=(show (S.offDiag.card:ℝ)≤(S.card:ℝ)^2 by exact_mod_cast zc).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) bV 2)
  have geo:=geom_poly (H:=H) (U:=U) h0 u0 (Nat.cast_nonneg D.card) (Nat.cast_nonneg S.card) (Nat.cast_nonneg S.offDiag.card)
    (Nat.cast_nonneg t) v100 hV up dmax bV zV tV
  have ker:=HostPaperPatternLaw.kernel_budget n host (I.map point) (Q.map point) E.width
  have pos : 0≤L := by dsimp only [L,leading];positivity [ker.1,a.1,b.1]
  have lcap : L≤(2*W E.H)^t := by
    have al:=pow_le_one₀ a.1 a.2 (n:=I.length);have be:=pow_le_one₀ b.1 b.2 (n:=Q.length)
    have one:=(mul_le_mul al be (pow_nonneg b.1 _) zero_le_one).trans_eq (one_mul _)
    have wk:=ker.2
    rw [List.length_map] at wk
    change _ ≤ (W E.H)^Q.length at wk
    have wp : 1≤W E.H := one_le_pow₀ (by linarith only [E.width])
    exact (mul_le_of_le_one_left ker.1 one).trans (wk.trans ((pow_le_pow_right₀ wp (by dsimp [t];omega)).trans
      (pow_le_pow_left₀ (zero_le_one.trans wp) (by linarith only [wp]) t)))
  have uq : ((2*W E.H:ℚ):ℝ)=U := by simp only [W,U,H,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_add,Rat.cast_one]
  have Lcap:=(Rat.cast_le (K:=ℝ)).mpr lcap
  rw [Rat.cast_pow,uq] at Lcap
  have ur:=pow_le_pow_left₀ u0 up t
  rw [←pow_mul] at ur
  have D0 : 0≤1+(D.card:ℝ) := by positivity
  have formal : (L:ℝ)*(4*(1+(D.card:ℝ))*H*(S.card:ℝ)*(j:ℝ)*H^S.card)≤V^(9*t+(8+S.card)) := by
    apply (mul_le_mul (Lcap.trans ur) (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
      (mul_le_mul (show (4:ℝ)≤V by linarith only [v100]) dmax D0 v0)
      hV h0 (by positivity)) bV (Nat.cast_nonneg _) (by positivity)) jV (Nat.cast_nonneg _) (by positivity))
      (pow_le_pow_left₀ h0 hV S.card) (pow_nonneg h0 _) (by positivity)) (by positivity) (pow_nonneg v0 _)).trans_eq
    rw [pow_add,pow_add V 8]
    congr 2;ring
  let factor:=((S.card:ℝ)*(t*(2*U+4*(1+D.card:ℝ)*U^2))+S.offDiag.card*(4*U^3+8*(1+D.card:ℝ)*U^4))
  have actual : U^t*(4*factor)≤V^(9*t+45) := (mul_le_mul ur geo (by positivity) (pow_nonneg v0 _)).trans_eq (pow_add ..).symm
  let k:=66*(j+1)
  have act :=actual.trans (pow_le_pow_right₀ v1 (by dsimp [k,j];omega : 9*t+45≤k))
  have form:=formal.trans (pow_le_pow_right₀ v1 (by dsimp [k,j];omega : 9*t+(8+S.card)≤k))
  have power : V^k=Real.exp (66*((j:ℝ)+1)*Real.log V) := by
    simpa only [k,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Real.exp_log (zero_lt_one.trans_le v1)]
      using (Real.exp_nat_mul (Real.log V) k).symm
  have dom {a : ℝ} (ha : a≤V^k) : a/(n:ℝ)≤envelope n H j := by
    rw [div_eq_mul_one_div,power] at *
    exact (mul_le_mul ha (PaperPattern.reciprocal_rate xp).1 (by positivity) (Real.exp_pos _).le).trans_eq (mul_comm ..)
  have A:=dom act
  have B:=dom form
  have positiveLead : 0≤HostProbe.leading n host E.H E.α E.β I Q := pos
  unfold queryError
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,
    abs_of_nonneg positiveLead]
  change 4*U^t/(n:ℝ)*factor+envelope n H j+
    (L:ℝ)*(4*(1+(D.card:ℝ))*H/(n:ℝ)*(S.card:ℝ)*((t:ℝ)+2*(S.card:ℝ))*H^S.card)≤3*envelope n H j
  have jcast : (j:ℝ)=(t:ℝ)+2*(S.card:ℝ) := by simp only [j,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [←jcast]
  simp only [div_eq_mul_inv] at A B ⊢
  linarith only [A,B]

theorem all_subset_errors {c n host} (E : HostPopulation.Construction c n host) (I Q : List ThirdLayer.Site) (A : Finset Axis)
    (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1) (hh : (100:ℝ)≤E.H) :
    ∑S∈A.powerset,queryError E I Q S ≤
      3*(2:ℝ)^A.card*envelope n E.H (I.length+Q.length+2*A.card) := by
  let Emax:=envelope n E.H (I.length+Q.length+2*A.card)
  have bound (S) (hs : S∈A.powerset) : queryError E I Q S≤3*Emax := by
    have cap:=Finset.card_le_card (Finset.mem_powerset.mp hs)
    have mono:=envelope_mono n (H:=(E.H:ℝ)) (by exact_mod_cast E.width) (by omega : I.length+Q.length+2*S.card≤I.length+Q.length+2*A.card)
    exact (vacancy_error_bound E I Q S a b hh).trans (mul_le_mul_of_nonneg_left mono (by norm_num))
  apply (Finset.sum_le_sum bound).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  ring

end
end NoFourCircle.HostProbe
