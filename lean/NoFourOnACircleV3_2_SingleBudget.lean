import NoFourOnACircleV3_2_SingleRoot
import NoFourOnACircleV3_2_AxisDiscrepancy
/-! # Rank and source probability budgets for all three one-root first moments -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer BandwidthImplementation
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 1024

theorem single_base_cost {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (p : ThirdLayer.Site) (hp : p∈grid n) (b : Direction) (hb : b∈(model E).dirs) (v : RootCondition) (f : Bool) :
    cost (singleBase (model E) n p b v f) n≤(10^9*sourceCap E.H)^16*(4/(n:ℚ)^v.size) := by
  let m:=model E
  let L:=leftFactors m n (p,p) b f
  let D:=sourceCap E.H
  have hd : (2:ℚ)^512≤D:=by dsimp [D,sourceCap];linarith only [E.width]
  have d1 : 1≤D:=(one_le_pow₀ (by norm_num : (1:ℚ)≤2)).trans hd
  have resp : 9*E.H≤D := le_add_of_nonneg_left (by positivity)
  have c1 : 1≤10^9*D:=by linarith only [d1]
  have len:=factors_length m rfl (p,p) b f
  have cap : L.length≤8:=len
  have step (T) (ht : T∈L) (V : Poly) (sv : bounded V 100) : cost (times T V) n≤10^9*D*cost V n:=
    one_factor_budget E.positive m (p,p) b f D d1 ((square_denominator E α β p hp).trans hd)
      (fun d _ s=>((square_response E α β d p s).2).trans resp) (row_length E p) T ht V sv
  have cc:=chain_budget n L (v.seed n b) 2 6 100 (seed_degree n b v) (factors_degree m (p,p) b f) (by omega) _
    (zero_le_one.trans c1) step
  rw [singleBase,free_mul]
  exact cc.trans (mul_le_mul (pow_le_pow_right₀ c1 (by omega : L.length≤16)) (seed_budget E b hb v)
    (budget_nonneg _ _) (pow_nonneg (zero_le_one.trans c1) _))

theorem single_source_cost {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (p : ThirdLayer.Site) (hp : p∈grid n) (b : Direction) (hb : b∈(model E).dirs) (v : RootCondition) (k : ℕ) :
    let m:=model E
    let P:=singlePoly m n p b v k
    cost (P false) n+cost (P true) n≤4*((k:ℚ)+1)*(orderFactor m k)^k*(10^9*sourceCap E.H)^16/(n:ℚ)^v.size := by
  intro m P
  let J:=remainingSlots p (keepForced b) m.dirs
  let base:=singleBase m n p b v
  have size (f : Bool) : bounded (base f) 68:=fun z hz=>(base_source_degree E p b v f z hz).trans (by decide)
  let C:=((68+3*k+2:ℕ):ℚ)^2
  let B:=(10^9*sourceCap E.H)^16*(4/(n:ℚ)^v.size)
  have bb (f): cost (base f) n≤B:=single_base_cost E α β p hp b hb v f
  have jLen : J.length≤4*m.dirs.length := by
    exact (slots_length p (keepForced b) m.dirs).trans (by omega)
  have len (t : Test) (ht : t∈J) : ((grid n).filter (fun x=>x≠t.root ∧ aligned t.dir t.root x=true)).card≤n := by
    have inside : t.dir∈m.dirs := rem_dir _ _ _ t ht
    apply (Finset.card_le_card ?_).trans (row_length E t.root t.dir inside)
    intro x hx;exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.2⟩
  have c1 : 1≤C := by apply one_le_pow₀;exact_mod_cast (show 1≤68+3*k+2 by omega)
  let T:=orderFactor m k^k
  have one (v : ℕ) (vv : v≤k) : (Bonferroni.binom J.length v:ℚ)*C^v≤T := order_count jLen vv C c1
  have tot : (∑v∈Finset.range k,(Bonferroni.binom J.length v:ℚ)*C^v)≤(k:ℚ)*T := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.range k) (fun v hv=>one v (Finset.mem_range.mp hv).le)
  have t0 : 0≤T := by dsimp [T,orderFactor];positivity
  have pre:=trunc_budget n E.positive m.heavy (singleBase m n p b v false) 68 k (size false) J len k le_rfl
  have endp:=order_budget n E.positive m.heavy (singleBase m n p b v true) 68 k (size true) J len k le_rfl
  have pt:=pre.trans (mul_le_mul tot (bb false) (budget_nonneg _ n) (mul_nonneg (Nat.cast_nonneg _) t0))
  have et:=endp.trans (mul_le_mul (one k le_rfl) (bb true) (budget_nonneg _ n) t0)
  exact (add_le_add pt et).trans_eq (by dsimp [B,T];ring)

def singleMoment {c n} (E : Construction c n) (p : ThirdLayer.Site) (b : Direction) (v : RootCondition) : ℚ :=
  let X:=asExperiment E
  ∑o∈X.atoms,X.law.mass o*(if v.event b (X.first o) (X.second o) then (model E).actual (X.first o) (X.second o) p else 0)

def singlePinned {c n} (E : Construction c n) (p : ThirdLayer.Site) (b : Direction) (v : RootCondition) (k : ℕ) (next : Bool) : ℝ :=
  (predicted (singlePoly (model E) n p b v k next) (PopulationTransfer.leading n E.α E.β E.H):ℚ)

def singleSourceBound (c : ℝ) (n k : ℕ) := (n:ℝ)^(-(2/5):ℝ)*Real.exp (20000*((k:ℝ)+1)*Real.log ((realWidth c n+2)*((k:ℝ)+2)))

theorem single_source_reduction {c n} (E : Construction c n) (law : PatternLaw E) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (p : ThirdLayer.Site) (hp : p∈grid n) (b : Direction) (hb : b∈(model E).dirs) (v : RootCondition) (ok : v.support n b)
    (k : ℕ) (rank : 68+3*k≤R n) (hh : (100:ℝ)≤E.H) :
    |(singleMoment E p b v:ℝ)-singlePinned E p b v k false|≤singlePinned E p b v k true+singleSourceBound c n k/(n:ℝ)^v.size := by
  have z:=single_leading E law b hb v ok p k rank
  dsimp only at z
  apply z.trans
  apply add_le_add le_rfl
  let e:=envelope n (E.H:ℝ) (68+3*k)
  let A:=(k+1:ℝ)*(orderFactor (model E) k:ℝ)^k*(10^9*(sourceCap E.H:ℝ))^16
  have e0 : 0≤e:=by dsimp [e,envelope];positivity
  have a0 : 0≤A:=by
    have t : 0≤(orderFactor (model E) k:ℝ):=by unfold orderFactor;positivity
    dsimp only [A];positivity
  have bnd:=(Rat.cast_le (K:=ℝ)).mpr (single_source_cost E α β p hp b hb v k)
  push_cast at bnd
  have mult:=mul_le_mul_of_nonneg_left bnd e0
  apply mult.trans
  change e*(4*_*_^k*_^16/(n:ℝ)^v.size)≤_
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have rate:=source_error E hh k
  push_cast at rate
  calc
    _ = e*(4*A):=by dsimp [A];ring
    _ ≤ e*(18*A):=mul_le_mul_of_nonneg_left (by linarith only [a0]) e0
    _ ≤ singleSourceBound c n k:=by simpa only [A,e,singleSourceBound,mul_assoc] using rate
end
end NoFourCircle.ThirdLayer.SquareReference
