import NoFourOnACircleV3_2_SquareCosts
import NoFourOnACircleV3_2_OldSpread

/-! # Both discarded root-pair losses for the physically weighted square -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale SecondGraph
open FirstSource FirstLineGraph FirstDirections JointPattern JointPattern.History
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

def omittedMass {c n} (E : Construction c n) (a : Axis) : ℚ :=
  let X:=asExperiment E
  let m:=model E
  let A:=reflectedPairs (grid n) m.heavy a
  let p:=meanPair X.atoms X.law.mass X.first X.second m a
  ((∑e∈A,|p e e|)+∑e∈A,∑f∈A.filter (fun f=>f≠e ∧ Exceptional (angleSet n) e f),|p e f|)/(n:ℚ)^2

private theorem old_spread {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1)
    (T : Finset ThirdLayer.Site) (len : T.card≤2) :
    let X:=asExperiment E
    marginal X.atoms X.law.mass (oldUnion X) T≤4*(2*W E.H/(n:ℚ))^T.card := by
  let X:=asExperiment E
  have gt : (1:ℚ)<B n :=by exact_mod_cast (show 1<B n by have b:=E.window.base;omega)
  have eps : εn n≤1 :=(zpow_lt_one_of_neg₀ gt (by norm_num : (-51000:ℤ)<0)).le
  have hs : 0≤E.σ:=by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/20):ℝ)).trans E.slack.1
  have np : (n:ℚ)≠0:=by exact_mod_cast (show n≠0 by have h:=E.positive;omega)
  have mul : E.α/(n:ℚ)=E.μ:=by unfold Construction.α;field_simp
  have src:=E.firstLaw;rw [←mul] at src
  have size : T.card≤(B n)^10001 := (len.trans (by have b:=E.window.base;omega : 2≤B n)).trans (Nat.le_self_pow (by decide : 10001≠0) _)
  exact old_union_spread X E.α (εn n) _ α.1 α.2 eps hs src _ size size

theorem old_single {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (p : ThirdLayer.Site) :
    let X:=asExperiment E
    (∑o∈X.atoms,if p∈X.first o++X.second o then X.law.mass o else 0)≤8*W E.H/n := by
  intro X
  have mem (o) (x) : x∈oldUnion X o ↔ x∈X.first o++X.second o := by simp [oldUnion]
  have t:=old_spread E α {p} (by simp)
  dsimp only at t
  change marginal X.atoms X.law.mass (oldUnion X) {p}≤_ at t
  simp only [marginal,event,Finset.singleton_subset_iff,mem,mul_ite,mul_one,mul_zero,Finset.card_singleton,pow_one] at t
  apply t.trans_eq
  ring

theorem square_omitted_mass {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1)
    (β : 0≤E.β ∧ E.β≤1) (a : Axis) (hh : (100:ℚ)≤E.H) :
    omittedMass E a≤5*E.H^2600/(n:ℚ) := by
  let X:=asExperiment E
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
  have mem (o) (p) : p∈oldUnion X o ↔ p∈X.first o++X.second o := by simp [oldUnion]
  have one p : (∑o∈X.atoms,if p∈X.first o++X.second o then X.law.mass o else 0)≤K/n := old_single E α p
  have two p q (neq : p≠q) : (∑o∈X.atoms,if p∈X.first o++X.second o ∧ q∈X.first o++X.second o then X.law.mass o else 0)≤(K/n)^2 := by
    have cnt : ({p,q}:Finset ThirdLayer.Site).card=2:=Finset.card_pair neq
    have t:=old_spread E α {p,q} (by rw [cnt])
    dsimp only at t
    change marginal X.atoms X.law.mass (oldUnion X) {p,q}≤_ at t
    simp only [marginal,event,Finset.insert_subset_iff,Finset.singleton_subset_iff,mem,mul_ite,mul_one,mul_zero,cnt] at t
    apply t.trans
    have pos:=sq_nonneg (W E.H/(n:ℚ))
    dsimp [K];ring_nf at pos ⊢;linarith only [pos]
  have calc' :=both_losses_on X.atoms X.law.mass X.first X.second (model E) (angleSet n) dirs a n E.positive w K U w0 k0 wu ku du
    (fun o _=>X.law.nonneg o) (fun o _ p hp=>square_weight_cap E α β (X.first o) (X.second o) p hp) one two
  exact calc'.trans_eq (by dsimp [U];rw [←pow_mul])

end
end NoFourCircle.ThirdLayer.SquareReference
