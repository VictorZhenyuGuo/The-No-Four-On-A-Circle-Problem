import NoFourOnACircleV3_2_FirstSource
import NoFourOnACircleV3_2_FullPattern

/-! # Joint four-direction average for the constructed first matching -/
namespace NoFourCircle.FirstSource
open FirstDirections FirstLineGraph RootTestGeometry RootTestVariance RowConditional
open JointPattern.Grid PaperPattern
noncomputable section

theorem dirs_nonzero {r : ℕ} (d : GridPoint) (hd : d∈dirs r) : d.x≠0 ∨ d.y≠0 := by
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hd
  have pos:=(Finset.mem_filter.mp (Finset.mem_toList.mp hv : v∈FirstDirections.heavy r)).2.1
  change v.1≠0 ∨ v.2≠0
  unfold forward at pos
  omega

theorem dirs_special {r : ℕ} (hr : 1≤r) (e : Dir) : dir e∈dirs r := by
  let v : ZPoint := ((dir e).x,(dir e).y)
  apply List.mem_map.mpr
  refine ⟨v,Finset.mem_toList.mpr ?_,rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨(mem_box ..).mpr ?_, ?_⟩
  · have one : height v=1 := by cases e <;> decide
    rwa [one]
  · cases e <;> decide

theorem dirs_small {r : ℕ} {d : GridPoint} (hd : d∈(dirs r).toFinset) :
    Rejection.Pools.small r d := by
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hd)
  have p:=(Finset.mem_filter.mp (Finset.mem_toList.mp hv : v∈FirstDirections.heavy r)).1
  obtain ⟨a,b⟩:=Finset.mem_product.mp p
  exact ⟨abs_le.mpr (Finset.mem_Icc.mp a),abs_le.mpr (Finset.mem_Icc.mp b)⟩

/-- One and the same probability law simultaneously supplies every
frozen/free four-direction product, at every allowed order and bandwidth. -/
theorem first_average : ∀ᶠ n : ℕ in Filter.atTop,
    let r:=PaperScale.R n
    let ds:=dirs r
    let G:=firstGraph n r
    let μ:=PaperScale.paperIntensity n (NibbleSchedule.canonicalSlots G (fun _=>1)) (theta r) n
    let ε:=NibbleScale.scale (PaperScale.B n) (-51000)
    ∃ L : FiniteLaw GridPoint, SourceLaw L (gridOK n ds) μ ε ((PaperScale.B n)^10001) ∧
      ∀ (H : ℚ) (cap : ℕ) (I Q : List GridPoint),
      2<H → μ*H≤1 → cap≤(PaperScale.B n)^10001 →
      I.Nodup → Q.Nodup → gridOK n ds I=true → gridOK n ds Q=true →
      (∀p∈Q,p∉I) → I.length+4*Q.length≤cap →
      |mean L (fun o=>occurs I o*raw n H Q o)-μ^I.length*kernels n H I Q|≤
        error n cap ds I Q μ H ε := by
  filter_upwards [first_source,PaperScale.eventually_window,Filter.eventually_ge_atTop 2] with n res w hn
  obtain ⟨L,src,legal,al,au⟩:=res
  refine ⟨L,src,?_⟩
  intro H cap I Q hp mh bound nd nq ok okQ dis siz
  let r:=PaperScale.R n
  let ds:=dirs r
  let G:=firstGraph n r
  let μ:=PaperScale.paperIntensity n (NibbleSchedule.canonicalSlots G (fun _=>1)) (theta r) n
  let ε:=NibbleScale.scale (PaperScale.B n) (-51000)
  have mp : 0≤μ := by
    have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have b : 16≤PaperScale.B n := (show 16≤(2:ℕ)^4 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (by decide)).trans w.huge)
    have big : (16:ℝ)≤PaperScale.x n := (show (16:ℝ)≤PaperScale.B n by exact_mod_cast b).trans w.lower
    have bnd : (n:ℝ)^(-(1/100000):ℝ)≤1/16 := by
      rw [Real.rpow_neg npos.le]
      change (PaperScale.x n)⁻¹≤1/16
      simpa [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<16) big
    have alpha : 0<(n:ℝ)*(μ:ℝ) := by change 1-12*_≤(n:ℝ)*(μ:ℝ) at al;linarith only [al,bnd]
    exact_mod_cast (nonneg_of_mul_nonneg_right alpha.le npos)
  have small : (n:ℚ)*μ≤1 := by
    have h : (n:ℝ)*(μ:ℝ)≤1 := au.trans (by have := Real.rpow_nonneg (show 0≤(n:ℝ) by positivity) (-(1/100000):ℝ);linarith)
    exact_mod_cast h
  have bp : (1:ℚ)<PaperScale.B n := by exact_mod_cast (show 1<PaperScale.B n by have := w.base;omega)
  have ep : 0≤ε ∧ ε≤1 :=
    ⟨(zpow_pos (zero_lt_one.trans bp) _).le,(zpow_lt_one_of_neg₀ bp (show (-51000:ℤ)<0 by decide)).le⟩
  apply old_kernel n cap ds dirs_nonzero (dirs_special w.positiveR) L μ H ε mp hp ep small mh
    (fun S h lim=>src S h (lim.trans bound)) legal I Q nd nq ok okQ dis
  simpa only [root_lines_length] using siz

end
end NoFourCircle.FirstSource
