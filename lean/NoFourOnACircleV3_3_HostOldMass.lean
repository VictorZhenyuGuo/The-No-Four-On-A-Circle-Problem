import NoFourOnACircleV3_3_HostExpectedSize
import NoFourOnACircleV3_3_HostMomentSetup

/-! # Near-full old mass with the actual host density -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstSource FirstDirections PaperScale SquareReference PopulationTransfer TwoColourPopulation
open BandwidthImplementation RootTestGeometry RootTestVariance JointPattern.Grid
noncomputable section

theorem old_mass_bound {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (near : HostThird.NearUnit E) (w : MomentPaperWindow E)
    (inside : ∀p∈host,p∈squarePoints n) (rank : 2≤R n)
    (width : (E.H:ℝ)≤(n:ℝ)^(1/100000:ℝ))
    (δ : ℚ) (non : 0≤δ) (env : envelope n E.H 2≤(δ:ℝ))
    (small : 4*(δ:ℝ)≤(realWidth c n)^(-20:ℝ)) :
    2*(HostTransfer.modelData E).density*(n:ℚ)-30*(n:ℚ)/E.H≤
      E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ)) := by
  let D:=HostTransfer.modelData E
  have hq : (0:ℚ)<E.H:=by linarith only [E.width]
  have hn : (0:ℚ)<n:=by exact_mod_cast E.positive
  have hr : (0:ℝ)<E.H:=by exact_mod_cast (show (0:ℚ)<E.H by linarith only [E.width])
  have nr : (0:ℝ)<n:=by exact_mod_cast E.positive
  have u : (n:ℝ)^(-(1/100000):ℝ)≤1/(E.H:ℝ) := by
    rw [Real.rpow_neg nr.le]
    simpa only [one_div] using inv_anti₀ hr width
  have aa : 2-28/E.H≤E.α+E.β := by
    have q : (2:ℝ)-28/(E.H:ℝ)≤(E.α:ℝ)+(E.β:ℝ) := by
      have a:=near.1.1;have b:=near.2.1
      simp only [div_eq_mul_inv,one_mul] at u ⊢
      linarith only [a,b,u]
    exact_mod_cast q
  have dcap : δ≤1/E.H := by
    let G:=realWidth c n
    have G1 : 1≤G:=by have h:=w.width.trans E.bandwidth.2;dsimp only [G];linarith only [h]
    have hpow : (E.H:ℝ)≤G^20 := E.bandwidth.2.trans (le_self_pow₀ G1 (by decide : 20≠0))
    have rpow : G^(-20:ℝ)=1/G^20 := by
      rw [Real.rpow_neg (zero_le_one.trans G1),show (20:ℝ)=(20:ℕ) by norm_num,Real.rpow_natCast,one_div]
    have e : (δ:ℝ)≤1/(E.H:ℝ) := by
      have δ0 : (0:ℝ)≤δ:=by exact_mod_cast non
      have rate : G^(-20:ℝ)≤1/(E.H:ℝ):=by rw [rpow,one_div,one_div];exact inv_anti₀ hr hpow
      linarith only [small,δ0,rate]
    exact_mod_cast e
  have old:=HostTransfer.old_size_bound E law inside rank δ env
  have id : (host.card:ℚ)/n=D.density*n := by
    rw [HostThird.density_eq D inside]
    dsimp only [D,HostTransfer.modelData]
    field_simp
  have rho:=HostThird.density_bounds D
  have coeff : 2-30/E.H≤E.α+E.β-2*δ := by
    simp only [div_eq_mul_inv,one_mul] at aa dcap ⊢
    linarith only [aa,dcap]
  have scaled:=mul_le_mul_of_nonneg_left coeff (mul_nonneg rho.1 hn.le)
  have loss : D.density*(n:ℚ)*(30/E.H)≤30*(n:ℚ)/E.H := by
    have h:=mul_le_mul_of_nonneg_right rho.2 (show 0≤(n:ℚ)*(30/E.H) by positivity)
    convert h using 1 <;> ring
  rw [show (host.card:ℚ)*(E.α+E.β-2*δ)/n=((host.card:ℚ)/n)*(E.α+E.β-2*δ) by ring,id] at old
  change 2*D.density*(n:ℚ)-30*(n:ℚ)/E.H≤_
  simp only [div_eq_mul_inv] at old scaled loss ⊢
  nlinarith only [old,scaled,loss]

theorem eventual_old_mass {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∀(host : Finset GridPoint) (E : HostPopulation.Construction c n host),
      HostPopulation.PatternLaw E → HostThird.NearUnit E → MomentPaperWindow E →
      (∀p∈host,p∈squarePoints n) → 2≤R n →
      2*(HostTransfer.modelData E).density*(n:ℚ)-30*(n:ℚ)/E.H≤
        E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ)) := by
  filter_upwards [HostThird.width_power cp 100 (by decide),HostFrozenLine.real_zero_rate cp] with n width rate
  intro host E law near w inside rank
  have nr : (0:ℝ)<n:=by exact_mod_cast E.positive
  have hnon : (0:ℝ)≤E.H:=by exact_mod_cast (show (0:ℚ)≤E.H by linarith only [E.width])
  have eq : (n:ℝ)^(1/1000:ℝ)=((n:ℝ)^(1/100000:ℝ))^100 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul nr.le]
    congr 1
    norm_num
  have bound : (E.H:ℝ)≤(n:ℝ)^(1/100000:ℝ) := by
    apply (pow_le_pow_iff_left₀ hnon (Real.rpow_nonneg nr.le _) (by decide : 100≠0)).mp
    exact (width host E).trans_eq eq
  obtain ⟨δ,non,env,_,small⟩:=rate host E w.width
  exact old_mass_bound E law near w inside rank bound δ non env small

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
