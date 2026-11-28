import NoFourOnACircleV3_3_HostRootLosses
import NoFourOnACircleV3_3_HostSpread
import NoFourOnACircleV3_3_HostThirdLoadCompensation
import NoFourOnACircleV3_2_OldSpread

/-! # Both discarded root-pair losses for the physically weighted square -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale SecondGraph
open FirstSource FirstLineGraph FirstDirections JointPattern JointPattern.History
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

theorem host_weight_cap {c n host} (E : HostPopulation.Construction c n host)
    (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (aa : 0≤E.α ∧ E.α≤1) (bb : 0≤E.β ∧ E.β≤1)
    (S T : List ThirdLayer.Site) (p : ThirdLayer.Site) (hp : p∈(HostTransfer.modelData E).sites) :
    |(HostTransfer.modelData E).model.actual S T p|≤(2:ℚ)^512*(9*E.H)^4 :=
  actual_weight_cap (HostTransfer.modelData E).model S T p E.H ((2:ℚ)^512) (by linarith only [E.width])
    (SquareReference.specials_four (R n))
    (fun d _=>HostThird.model_kernel_bounds (HostTransfer.modelData E) E.width d p)
    (HostThird.compensate_uniform (HostTransfer.modelData E) lw)
    (HostThird.model_denominator (HostTransfer.modelData E) E.window E.positive aa bb p hp)

def omittedMass {c n host} (E : HostPopulation.Construction c n host) (a : Axis) : ℚ :=
  let m:=(HostTransfer.modelData E).model
  let A:=reflectedSupport E a
  let p:=meanPair (HostTransfer.atoms E) E.population.mass (HostTransfer.first E) (HostTransfer.second E) m a
  ((∑e∈A,|p e e|)+∑e∈A,∑f∈A.filter (fun f=>f≠e ∧ Exceptional (angleSet n) e f),|p e f|)/(n:ℚ)^2

theorem old_spread {c n host} (E : HostPopulation.Construction c n host) (α : 0≤E.α ∧ E.α≤1)
    (T : Finset ThirdLayer.Site) (len : T.card≤2) :
    JointPattern.marginal (HostTransfer.atoms E) E.population.mass (HostTransfer.oldUnion E) T≤4*(2*W E.H/(n:ℚ))^T.card := by
  have size : T.card≤(B n)^10001 := (len.trans (by have b:=E.window.base;omega : 2≤B n)).trans (Nat.le_self_pow (by decide : 10001≠0) _)
  have hs : 0≤E.σ := by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/20):ℝ)).trans E.slack.1
  have ml : 0≤E.μ := by unfold HostPopulation.Construction.α at α;exact nonneg_of_mul_nonneg_right α.1 (by exact_mod_cast E.positive : (0:ℚ)<n)
  exact HostTransfer.old_union_spread E ml α.2 hs T size size

theorem old_single {c n host} (E : HostPopulation.Construction c n host) (α : 0≤E.α ∧ E.α≤1) (p : ThirdLayer.Site) :
        (∑o∈HostTransfer.atoms E,if p∈HostTransfer.first E o++HostTransfer.second E o then E.population.mass o else 0)≤8*W E.H/n := by
  have mem (o) (x) : x∈HostTransfer.oldUnion E o ↔ x∈HostTransfer.first E o++HostTransfer.second E o := by simp [HostTransfer.oldUnion]
  have t:=old_spread E α {p} (by simp)
  change JointPattern.marginal (HostTransfer.atoms E) E.population.mass (HostTransfer.oldUnion E) {p}≤_ at t
  simp only [JointPattern.marginal,JointPattern.event,Finset.singleton_subset_iff,mem,mul_ite,mul_one,mul_zero,Finset.card_singleton,pow_one] at t
  apply t.trans_eq
  ring

theorem host_omitted_mass {c n host} (E : HostPopulation.Construction c n host) (α : 0≤E.α ∧ E.α≤1)
    (β : 0≤E.β ∧ E.β≤1) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (a : Axis) (hh : (100:ℚ)≤E.H) :
    omittedMass E a≤5*E.H^2600/(n:ℚ) := by
  let U:=E.H^520
  let w:=(2:ℚ)^512*(9*E.H)^4
  let K:=8*W E.H
  have h1 : 1≤E.H:=by linarith only [hh]
  have h0:=zero_le_one.trans h1
  have w0 : 0≤w:=by dsimp [w];positivity
  have k0 : 0≤K:=by dsimp [K,W];positivity
  have x : 9*E.H≤E.H^2 := (mul_le_mul_of_nonneg_right (by linarith only [hh] : 9≤E.H) h0).trans_eq (sq _).symm
  have wu : w≤U := by
    apply (mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℚ)≤2) (by linarith only [hh] : 2≤E.H) 512)
      (pow_le_pow_left₀ (by positivity) x 4) (by positivity) (pow_nonneg h0 _)).trans_eq
    dsimp [U];rw [←pow_mul,←pow_add]
  have ku : K≤U := by
    have cap : 1+E.H≤E.H^2:=by nlinarith only [hh,sq_nonneg (E.H-2)]
    change 8*(1+E.H)^4≤_
    apply (mul_le_mul (by linarith only [hh] : 8≤E.H) (pow_le_pow_left₀ (by linarith only [hh]) cap 4) (by positivity) h0).trans
    rw [←pow_mul,←pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  have rr : (R n:ℚ)≤E.H:=by exact_mod_cast E.bandwidth.1
  have cnt : (angleSet n).card≤100*(R n)^2 := by simpa [angleSet,inventory] using heavy_rank (R n) E.window.positiveR
  have d3:= (show ((angleSet n).card:ℚ)≤100*(R n:ℚ)^2 by exact_mod_cast cnt).trans
    (mul_le_mul hh (pow_le_pow_left₀ (Nat.cast_nonneg _) rr 2) (sq_nonneg _) h0)
  rw [←pow_succ'] at d3
  have du : 1+((angleSet n).card:ℚ)≤U := by
    have d4:=mul_le_mul_of_nonneg_right (by linarith only [hh] : 2≤E.H) (pow_nonneg h0 3)
    rw [←pow_succ'] at d4
    change (angleSet n).card≤E.H^3 at d3
    change 2*E.H^3≤E.H^4 at d4
    apply (show 1+((angleSet n).card:ℚ)≤E.H^4 by linarith only [d3,d4,one_le_pow₀ h1 (n:=3)]).trans
    exact pow_le_pow_right₀ h1 (by decide)
  have dirs (d) (hd : d∈angleSet n) : d≠(0,0) := by
    have f:=(Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_toFinset.mp hd))).2.1
    rintro rfl;simp [FirstDirections.forward] at f
  have mem (o) (p) : p∈HostTransfer.oldUnion E o ↔ p∈HostTransfer.first E o++HostTransfer.second E o := by simp [HostTransfer.oldUnion]
  have one p : (∑o∈HostTransfer.atoms E,if p∈HostTransfer.first E o++HostTransfer.second E o then E.population.mass o else 0)≤K/n := old_single E α p
  have two p q (neq : p≠q) : (∑o∈HostTransfer.atoms E,if p∈HostTransfer.first E o++HostTransfer.second E o ∧ q∈HostTransfer.first E o++HostTransfer.second E o then E.population.mass o else 0)≤(K/n)^2 := by
    have cnt : ({p,q}:Finset ThirdLayer.Site).card=2:=Finset.card_pair neq
    have t:=old_spread E α {p,q} (by rw [cnt])
    change JointPattern.marginal (HostTransfer.atoms E) E.population.mass (HostTransfer.oldUnion E) {p,q}≤_ at t
    simp only [JointPattern.marginal,JointPattern.event,Finset.insert_subset_iff,Finset.singleton_subset_iff,mem,mul_ite,mul_one,mul_zero,cnt] at t
    apply t.trans
    have pos:=sq_nonneg (W E.H/(n:ℚ))
    dsimp [K];ring_nf at pos ⊢;linarith only [pos]
  have calc' :=HostPairLoss.both_losses_on (HostTransfer.atoms E) E.population.mass (HostTransfer.first E) (HostTransfer.second E) (HostTransfer.modelData E).model (angleSet n) dirs a n E.positive (reflectedSupport E a) (reflected_grid E a) w K U w0 k0 wu ku du
    (fun o _=>E.population.nonneg o) (fun o _ e he=>host_weight_cap E lw α β (HostTransfer.first E o) (HostTransfer.second E o) e.1 (List.mem_toFinset.mp ((mem_pairs ..).mp he).1)) one two
  exact calc'.trans_eq (by dsimp [U];rw [←pow_mul])

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
