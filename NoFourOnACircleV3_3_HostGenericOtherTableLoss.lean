import NoFourOnACircleV3_3_HostIndependentDiscrepancy
import NoFourOnACircleV3_3_HostGenericOtherWindow

/-! # Complete independent integrals for frozen, single-partner, and empty templates -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 900000

theorem remaining_table_loss {c n host p q U V} (E : HostPopulation.Construction c n host) (k : ℕ) (window : Window E)
    (P : @Table (R n) n host p q U V) (clean : CleanDemands (demands n host p q U V P)) (Y : Finset (Table n host p q U V))
    (extend : ∀F∈Y,extendsRecord P F) (A : Table n host p q U V→List Axis) (T : List (Selector (R n)))
    (dim : 2*Fintype.card (Slots p q U V)≤68+4*k) (dim0 : 68+4*k≤R n) (ord : T.length≤k)
    (coeff pay : Table n host p q U V→ℚ) (cap : ∀F∈Y,|coeff F|≤outerRootCap E.H) (raw : ∀F∈Y,|pay F|≤outerRootCap E.H)
    (regular : ∀F∈Y,CleanDemands (demands n host p q U V F)→¬charged P F→coeff F*signedLeaves F (HostMergedRootLines.modelVacancies E) T (A F)=pay F) :
    let d:=(SecondGeometry.directions (R n)).card;let s:=prescribed (demands n host p q U V P)
    MergedRootLines.selectionCount (k) d*((|(∑F∈Y,coeff F*(tableLaw E F*signedLeaves F (HostMergedRootLines.modelVacancies E) T (A F)))-
        ∑F∈Y,tableLaw E F*pay F|:ℚ):ℝ)≤2*sourceError n E.H k/(n:ℝ)^s:=by
  intro d s;let m:=Fintype.card (Slots p q U V);let K:=outerRootCap E.H;let S:=MergedRootLines.selectionCount (k) d
  let diff (F : Table n host p q U V):=coeff F*signedLeaves F (HostMergedRootLines.modelVacancies E) T (A F)-pay F
  let Z:=Y.filter (fun F=>diff F≠0)
  have capK : 0≤K:=by dsimp only [K,outerRootCap];positivity [E.width]
  have bnd (F) (fy : F∈Y) : |diff F|≤2*K*2^T.length:=by
    have one : 1≤(2:ℚ)^T.length:=one_le_pow₀ (by norm_num)
    apply (abs_sub ..).trans;rw [abs_mul]
    apply (add_le_add (mul_le_mul (cap F fy) (signed_leaf_cap E F window.trial T (A F)) (abs_nonneg _) capK) (raw F fy)).trans
    nlinarith only [mul_nonneg capK (sub_nonneg.mpr one)]
  have non F (fz : F∈Z) (cF : CleanDemands (demands n host p q U V F)) : charged P F:=by
    by_contra no
    exact (Finset.mem_filter.mp fz).2 (sub_eq_zero.mpr (regular F (Finset.mem_filter.mp fz).1 cF no))
  have mass:=table_mass_budget E window.first window.second window.trial P clean (dim.trans dim0) Z
    (fun F fz=>extend F (Finset.mem_filter.mp fz).1) non
  have size : s≤2*m:=by have k:=all_orders (demands n host p q U V P) (prescribedEntry (demands n host p q U V P));rwa [dimension] at k
  have cut : ∑F∈Y,tableLaw E F*diff F=∑F∈Z,tableLaw E F*diff F:=by
    rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro F _;by_cases h:diff F=0 <;> simp [h]
  have sum : (∑F∈Y,coeff F*(tableLaw E F*signedLeaves F (HostMergedRootLines.modelVacancies E) T (A F)))-(∑F∈Y,tableLaw E F*pay F)=
      ∑F∈Z,tableLaw E F*diff F:=by rw [←cut,←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro F _;dsimp only [diff];ring
  rw [sum]
  have signed:=calc
    |∑F∈Z,tableLaw E F*diff F| ≤ ∑F∈Z,|tableLaw E F*diff F|:=Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑F∈Z,(2*K*2^T.length)*tableLaw E F:=by
      apply Finset.sum_le_sum;intro F fz;rw [abs_mul,abs_of_nonneg (tableLaw_nonneg E window.first window.second F),mul_comm]
      exact mul_le_mul_of_nonneg_right (bnd F (Finset.mem_filter.mp fz).1) (tableLaw_nonneg E window.first window.second F)
    _ = (2*K*2^T.length)*(∑F∈Z,tableLaw E F):=(Finset.mul_sum ..).symm
    _ ≤ _:=mul_le_mul_of_nonneg_left mass (mul_nonneg (mul_nonneg (by norm_num) capK) (by positivity))
  have S0 : 0≤S:=by dsimp only [S,MergedRootLines.selectionCount];positivity
  exact (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr signed) S0).trans (other_table_window E k window m s T.length dim size ord)

/-- The kept-axis policy product remains bounded on every table, including
tables with repeated bisectors or coinciding marks. -/
theorem kept_policy_bound {c n host p q U V} (E : HostPopulation.Construction c n host) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (window : Window E)
    (F : @Table (R n) n host p q U V) (b : Direction) (x : Site) (term : Index (R n)→Option Bool) :
    |policyProduct (HostTransfer.modelData E).model F x (indexes (R n) (keepForced b)) term|≤(9*E.H)^5:=by
  have pos : 1≤9*E.H:=by linarith only [E.width]
  have gate a : |1-(HostTransfer.modelData E).model.occupancy a|≤1:=by change |1-(HostTransfer.modelData E).occupancy a|≤1;have v:=window.trial a;rw [abs_le];constructor <;> linarith only [v.1,v.2]
  have cap (L : List (Index (R n))) : |policyProduct (HostTransfer.modelData E).model F x L term|≤(9*E.H)^L.length:=by
    induction L with
    | nil=>simp [policyProduct,Nibble.product]
    | cons i L ih=>
      change |(HostTransfer.modelData E).model.response _ _ _ true _*policyProduct (HostTransfer.modelData E).model F x L term|≤_
      rw [abs_mul,List.length_cons,pow_succ']
      exact mul_le_mul ((reference_trial_contract _ gate ..).trans (HostThird.response_cap (HostTransfer.modelData E) lw ..).2) ih (abs_nonneg _) (zero_le_one.trans pos)
  exact (cap _).trans (pow_le_pow_right₀ pos (kept_index_count _ _))

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
