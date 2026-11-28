import NoFourOnACircleV3_2_ThirdSize
namespace NoFourCircle.ThirdGraph
open FirstLineGraph FirstDirections SecondGraph PaperScale SecondMatching
open RootTestVariance TwoColourPopulation NibbleProcess FractionalClipping
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000

def factor (n : ℕ) (σ : ℚ) := max 0 (1-σ-NibbleScale.scale (B n) (-51000)-12/(B n:ℚ))

theorem factor_bounds {n} (w : Window n) {σ : ℚ} (sp : 0≤σ) : 0≤factor n σ ∧ factor n σ≤1:=by
  have b : (0:ℚ)<B n:=by exact_mod_cast (show 0<B n by have:=w.base;omega)
  have e : 0≤NibbleScale.scale (B n) (-51000):=(zpow_pos b _).le
  exact ⟨le_max_left ..,max_le (by norm_num) (by linarith only [e,sp,div_nonneg (by norm_num : (0:ℚ)≤12) b.le])⟩

theorem selection_factor {n} (w : Window n) (hn : 1≤n) (h : History n) (good : h.G.CodegreeCap (codeLimit n)) :
    let S:=intensity n h.D;let eps:=NibbleScale.scale (B n) (-51000)
    factor n h.σ≤(1-eps)*((n:ℚ)*S/h.W) ∧ (1-eps)*S≤h.W/(n:ℚ) := by
  let S:=intensity n h.D;let eps:=NibbleScale.scale (B n) (-51000)
  let a:ℚ:=n*S/h.W
  have i:=intensity_bounds w hn h.old h.D good h.lower h.upper
  have bb : (1:ℚ)<B n:=by exact_mod_cast (show 1<B n by have :=w.base;omega)
  have bn : (0:ℝ)<B n:=by exact_mod_cast (zero_lt_one.trans bb)
  have e0 : 0≤eps:=(zpow_pos (zero_lt_one.trans bb) _).le
  have e1 : eps≤1:=(zpow_lt_one_of_neg₀ bb (by decide : (-51000:ℤ)<0)).le
  have np : (0:ℚ)<n:=by exact_mod_cast (show 0<n by omega)
  have non : 0≤a:=div_nonneg (mul_nonneg np.le i.1) h.wp.le
  have relation : h.D*S=(1+h.σ)*a:=by dsimp [D₃,History.D,a];ring
  have top : (1+h.σ)*a≤1:=by rw [←relation];exact_mod_cast (i.2.2.trans (sub_le_self 1 (by positivity)))
  have up : a≤1:=by nlinarith only [top,mul_nonneg h.slack.1 non]
  have reciprocal : (n:ℝ)^(-(1/100000):ℝ)≤1/(B n:ℝ):=by
    have xlow : (B n:ℝ)≤(n:ℝ)^(1/100000:ℝ):=w.lower
    rw [Real.rpow_neg (by positivity)];simpa only [one_div] using inv_anti₀ bn xlow
  have bot : 1-12/(B n:ℚ)≤(1+h.σ)*a:=by
    have share : 1-12/(B n:ℝ)≤1-12*(n:ℝ)^(-(1/100000):ℝ):=by
      rw [show (12:ℝ)/(B n:ℝ)=12*(1/B n) by ring]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left reciprocal (by norm_num)) 1
    have lift (b d s : ℚ) (hr : (1:ℝ)-12/(b:ℝ)≤(d:ℝ)*(s:ℝ)) : (1:ℚ)-12/b≤d*s:=by
      apply (Rat.cast_le (K:=ℝ)).mp
      simpa only [Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul] using hr
    have qr:=lift (B n) h.D S (by simpa only [Rat.cast_natCast] using (share.trans i.2.1))
    rwa [←relation]
  have main : factor n h.σ≤(1-eps)*a:=by
    apply max_le (mul_nonneg (sub_nonneg.mpr e1) non)
    change 1-h.σ-eps-12/(B n:ℚ)≤_
    nlinarith only [bot,mul_nonneg h.slack.1 (sub_nonneg.mpr up),mul_nonneg e0 (sub_nonneg.mpr up)]
  refine ⟨main,(mul_le_of_le_one_left i.1 (sub_le_self _ e0)).trans ?_⟩
  apply (le_div_iff₀ np).mpr
  exact (mul_comm S (n:ℚ)) ▸(div_le_one h.wp).mp up

theorem cost_per_history {n} (w : Window n) (hn : 1≤n) (h : History n) (η : ℚ) (fail : h.failure≤η) (ηp : 0≤η) :
    factor n h.σ*total h.base h.newWeight/n -
      (n:ℚ)*h.W*(η+(if h.G.CodegreeCap (codeLimit n) then 0 else 1))≤
      (h.layer w hn).average (fun ys=>(ys.length:ℚ)):=by
  have np : (0:ℚ)<n:=by exact_mod_cast (show 0<n by omega)
  have base : (h.base.length:ℚ)≤(n:ℚ)^2:=by
    have l:=(Finset.card_le_univ h.base.toFinset)
    rw [List.toFinset_card_of_nodup h.nd,Fintype.card_fin] at l
    exact_mod_cast (show h.base.length≤n^2 by simpa [sq] using l)
  have bound:=(ThirdClipping.bounds h.G h.base h.raw h.cap (fun p=>(h.bound p).1) h.posCap).1
  have pos : 0≤total h.base h.newWeight:=List.sum_nonneg (by
    intro x hx;obtain ⟨p,_,rfl⟩:=List.mem_map.mp hx;exact (bound p).1)
  have maxw : total h.base h.newWeight≤(n:ℚ)^2*h.W:=by
    rw [total,←List.sum_toFinset _ h.nd]
    apply (Finset.sum_le_sum (fun p (_:p∈h.base.toFinset)=>(bound p).2.trans (h.bound p).2)).trans
    simpa only [Finset.sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup h.nd] using mul_le_mul_of_nonneg_right base h.wp.le
  let S:=intensity n h.D;let eps:=NibbleScale.scale (B n) (-51000)
  by_cases co:h.G.CodegreeCap (codeLimit n)
  · rw [if_pos co,add_zero];apply le_trans _ (h.expected_size w hn co)
    have I:=selection_factor w hn h co
    have B : (1-eps)*S≥0:=by
      have big:(1:ℚ)<B n:=by exact_mod_cast (show 1<B n by have:=w.base;omega)
      exact mul_nonneg (sub_nonneg.mpr (zpow_lt_one_of_neg₀ big (by decide : (-51000:ℤ)<0)).le) (intensity_bounds w hn h.old h.D co h.lower h.upper).1
    have per:=(mul_le_mul_of_nonneg_right I.1 (div_nonneg pos np.le))
    have penalty:=mul_le_mul (mul_le_mul I.2 base (Nat.cast_nonneg _) (div_nonneg h.wp.le np.le)) le_rfl ηp
      (mul_nonneg (div_nonneg h.wp.le np.le) (sq_nonneg _))
    have k:=(mul_le_mul_of_nonneg_left fail (mul_nonneg B (Nat.cast_nonneg h.base.length))).trans penalty
    have left: factor n h.σ*total h.base h.newWeight/n≤(1-eps)*S*(total h.base h.newWeight/h.W):=by
      convert per using 1
      all_goals field_simp
      all_goals ring
    have right : (1-eps)*S*(h.base.length*h.failure)≤n*h.W*η:=by
      convert k using 1
      all_goals field_simp
    change _≤(1-eps)*S*_
    rw [mul_sub]
    linarith only [left,right]
  · rw [if_neg co]
    have ft:=(mul_le_of_le_one_left pos (factor_bounds w h.slack.1).2).trans maxw
    have le : factor n h.σ*total h.base h.newWeight/n≤n*h.W:=by
      exact (div_le_iff₀ np).mpr (ft.trans_eq (by ring))
    apply le_trans _ (Finset.sum_nonneg (fun i (_:i∈Finset.univ)=>mul_nonneg ((h.layer w hn).nonneg i) (Nat.cast_nonneg _)))
    nlinarith only [le,mul_nonneg (mul_nonneg np.le h.wp.le) ηp]

end
end NoFourCircle.ThirdGraph
