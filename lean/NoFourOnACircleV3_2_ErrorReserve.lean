import NoFourOnACircleV3_2_SingleIntegrals

/-! # Reserving an additional bandwidth power in the two-root discrepancy budget -/
namespace NoFourCircle.ThirdLayer.SquareReference
open BandwidthImplementation
noncomputable section

theorem one_root_reserve (c : ℝ) (n k : ℕ) (big : 1≤realWidth c n)
    (h : (n:ℝ)^(-(2/5):ℝ)*Real.exp (20001*((k:ℝ)+1)*Real.log ((realWidth c n+2)*((k:ℝ)+2)))+
      20001*(realWidth c n)^(2001:ℝ)*256^k/(k.factorial:ℝ)≤(realWidth c n)^(-20:ℝ)) :
    oneRootError c n k≤(realWidth c n)^(-21:ℝ) :=by
  let G:=realWidth c n
  let V:=(G+2)*((k:ℝ)+2)
  let u:=((k:ℝ)+1)*Real.log V
  have gp : 0<G:=zero_lt_one.trans_le big
  have v1 : G≤V:=by dsimp [V];nlinarith only [big,Nat.cast_nonneg (α:=ℝ) k,mul_nonneg gp.le (Nat.cast_nonneg (α:=ℝ) k)]
  have lu : Real.log G≤u:=(Real.log_le_log gp v1).trans (le_mul_of_one_le_left (Real.log_nonneg (big.trans v1)) (by linarith only [Nat.cast_nonneg (α:=ℝ) k]))
  have step : G*Real.exp (20000*u)≤Real.exp (20001*u):=by
    rw [←Real.exp_log gp,←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [lu])
  have rate : G*singleSourceBound c n k≤(n:ℝ)^(-(2/5):ℝ)*Real.exp (20001*u):=by
    unfold singleSourceBound
    change G*((n:ℝ)^(-(2/5):ℝ)*Real.exp (20000*((k:ℝ)+1)*Real.log V))≤_
    rw [mul_assoc (20000:ℝ),show G*((n:ℝ)^(-(2/5):ℝ)*Real.exp (20000*u))=(n:ℝ)^(-(2/5):ℝ)*(G*Real.exp (20000*u)) by ring]
    exact mul_le_mul_of_nonneg_left step (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have shift (a : ℝ) : G*G^a=G^(1+a):=by rw [Real.rpow_add gp,Real.rpow_one]
  have power : G*G^(2000:ℝ)=G^(2001:ℝ):=by rw [shift];norm_num
  have tail : G*refTailBound c n k≤20001*G^(2001:ℝ)*256^k/(k.factorial:ℝ):=by
    unfold refTailBound
    change G*(20000*G^(2000:ℝ)*_/_)≤_
    rw [show G*(20000*G^(2000:ℝ)*(256:ℝ)^k/(k.factorial:ℝ))=20000*(G*G^(2000:ℝ))*(256:ℝ)^k/(k.factorial:ℝ) by ring,power]
    gcongr;norm_num
  have total : G*oneRootError c n k≤G^(-20:ℝ):=by
    unfold oneRootError
    rw [mul_add]
    apply (add_le_add rate tail).trans
    simpa only [mul_assoc] using h
  apply (le_of_mul_le_mul_left _ gp)
  rw [show G*G^(-21:ℝ)=G^(-20:ℝ) by rw [shift];norm_num]
  exact total

/-- Up to a full bandwidth factor is left for independently estimated pieces. -/
theorem spend_reserve {G C : ℝ} (pos : 0<G) (cap : C≤G) : C*G^(-21:ℝ)≤G^(-20:ℝ):=by
  apply (mul_le_mul_of_nonneg_right cap (Real.rpow_nonneg pos.le _)).trans_eq
  calc
    G*G^(-21:ℝ)=G^(1+(-21:ℝ)):=by rw [Real.rpow_add pos,Real.rpow_one]
    _=G^(-20:ℝ):=by norm_num

end
end NoFourCircle.ThirdLayer.SquareReference
