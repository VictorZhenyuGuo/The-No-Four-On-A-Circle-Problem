import NoFourOnACircleV3_2_PaperFirstMoments
import NoFourOnACircleV3_2_OldSpread

/-! # Finite conditional union estimates for the physical three-layer law -/
namespace NoFourCircle.ThirdLayer.ThirdSpread
open FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation JointPattern JointPattern.History
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

abbrev LastLayer {c n} (E : Construction c n) := E.population.Ω→Population (Finset Site)

def unionLaw {c n} (E : Construction c n) (last : LastLayer E) : Population (Finset Site) :=
  { Ω:=Σi : E.population.Ω,(last i).Ω
    outcome:=fun ij=>oldUnion (asExperiment E) ij.1∪(last ij.1).outcome ij.2
    mass:=fun ij=>E.population.mass ij.1*(last ij.1).mass ij.2
    nonneg:=fun ij=>mul_nonneg (E.population.nonneg _) ((last _).nonneg _)
    total:=by rw [Fintype.sum_sigma];simp_rw [←Finset.mul_sum,Population.total,mul_one];exact E.population.total }

def mixed {c n} (E : Construction c n) (last : LastLayer E) (A P : Finset Site) :=
  let X:=asExperiment E
  ∑j∈X.atoms,X.law.mass j*event (oldUnion X j) A*(last j).average (fun S=>event S P)

private theorem nonnegative_event (A B : Finset Site) : 0≤event A B:=by unfold event;split <;> norm_num

theorem union_by_labels {c n} (E : Construction c n) (last : LastLayer E) (Z : Finset Site) :
    (unionLaw E last).average (fun S=>event S Z)≤∑P∈Z.powerset,mixed E last (Z\P) P:=by
  let X:=asExperiment E
  let val j:=X.law.mass j*(last j).average (fun V=>event (oldUnion X j∪V) Z)
  have law : (unionLaw E last).average (fun S=>event S Z)=∑j∈X.atoms,val j:=by
    change (∑ij : Σj : E.population.Ω,(last j).Ω,E.population.mass ij.1*(last ij.1).mass ij.2*event (oldUnion X ij.1∪(last ij.1).outcome ij.2) Z)=_
    rw [Fintype.sum_sigma]
    change _=∑j∈Finset.univ.filter (fun j=>0<X.law.mass j),val j
    rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro j _
    by_cases pos : 0<X.law.mass j
    · rw [if_pos pos];dsimp only [val,Population.average];rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro l _;change E.population.mass j*_*_=E.population.mass j*(_*_);ring
    · have zero : E.population.mass j=0:=(not_lt.mp pos).antisymm (E.population.nonneg _)
      rw [if_neg pos];simp only [zero,zero_mul,Finset.sum_const_zero]
  have each (A V : Finset Site) : event (A∪V) Z≤∑P∈Z.powerset,event A (Z\P)*event V P:=by
    have nn (P : Finset Site) : 0≤event A (Z\P)*event V P:=mul_nonneg (nonnegative_event ..) (nonnegative_event ..)
    by_cases h : Z⊆A∪V
    · let P:=Z\A
      have mem : P∈Z.powerset:=Finset.mem_powerset.mpr Finset.sdiff_subset
      have onA : Z\P⊆A:=by intro x hx;by_contra miss;exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,miss⟩)
      have onV : P⊆V:=by intro x hx;exact (Finset.mem_union.mp (h (Finset.mem_sdiff.mp hx).1)).resolve_left (Finset.mem_sdiff.mp hx).2
      have self:=Finset.single_le_sum (s:=Z.powerset) (f:=fun Q=>event A (Z\Q)*event V Q) (fun i _=>nn i) mem
      simpa only [event,if_pos h,if_pos onA,if_pos onV,one_mul] using self
    · rw [event,if_neg h];exact Finset.sum_nonneg (fun i _=>nn i)
  rw [law]
  unfold mixed
  dsimp only
  rw [Finset.sum_comm];apply Finset.sum_le_sum;intro j _
  unfold val Population.average
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum;intro l _
  have q:=mul_le_mul_of_nonneg_left (each (oldUnion X j) ((last j).outcome l)) (mul_nonneg (X.law.nonneg j) ((last j).nonneg l))
  rw [Finset.mul_sum] at q
  apply le_trans _ (q.trans_eq ?_)
  · apply le_of_eq;ring
  · apply Finset.sum_congr rfl;intro P _;ring

def weightBound (H : ℚ) :=(2:ℚ)^512*(9*H)^4

/-- The conditional output of the clipped, thinned third sampler.
The upper bound may vary arbitrarily with the complete old configuration. -/
def ConditionalSpread {c n} (E : Construction c n) (last : LastLayer E) : Prop :=
  let X:=asExperiment E
  ∀j (P : Finset Site),P⊆grid n→P.card≤4→
    (last j).average (fun V=>event V P)≤2*(∏p∈P,(model E).actual (X.first j) (X.second j) p)/(n:ℚ)^P.card

theorem old_spread_twenty {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (A : Finset Site) (size : A.card≤80) :
    let X:=asExperiment E
    marginal X.atoms X.law.mass (oldUnion X) A≤4*(2*SecondGraph.W E.H/(n:ℚ))^A.card:=by
  intro X
  have gt : (1:ℚ)<B n:=by exact_mod_cast (show 1<B n by have z:=E.window.base;omega)
  have ep : εn n≤1:=(zpow_lt_one_of_neg₀ gt (by norm_num : (-51000:ℤ)<0)).le
  have hs : 0≤E.σ:=by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/20):ℝ)).trans E.slack.1
  have np : (n:ℚ)≠0:=by exact_mod_cast (show 0<n from E.positive).ne'
  have id : E.α/(n:ℚ)=E.μ:=by unfold Construction.α;field_simp
  have src:=E.firstLaw;rw [←id] at src
  have big : 80≤(B n)^10001:=by
    have base : 2≤B n:=by have z:=E.window.base;omega
    have low : 80≤(B n)^7:=(by decide : 80≤2^7).trans (Nat.pow_le_pow_left base 7)
    exact low.trans (pow_le_pow_right₀ (by omega) (by decide))
  exact old_union_spread X E.α (εn n) _ w.first.1 w.first.2 ep hs src A (size.trans big) (size.trans big)

theorem mixed_coarse {c n} (E : Construction c n) (w : MomentPaperWindow E) (last : LastLayer E)
    (conditional : ConditionalSpread E last) (A P : Finset Site) (aSize : A.card≤80) (pGrid : P⊆grid n) (pSize : P.card≤4) :
    mixed E last A P≤8*(2*SecondGraph.W E.H/(n:ℚ))^A.card*(weightBound E.H/(n:ℚ))^P.card:=by
  let X:=asExperiment E
  let b:=weightBound E.H/(n:ℚ)
  have zero : 0≤weightBound E.H:=by dsimp [weightBound];positivity
  have b0 : 0≤b:=div_nonneg zero (Nat.cast_nonneg _)
  have each (j) : (last j).average (fun V=>event V P)≤2*b^P.card:=by
    have bound (p) (hp : p∈P):=square_weight_cap E w.first w.second (X.first j) (X.second j) p (pGrid hp)
    have prod := (le_abs_self (∏p∈P,(model E).actual (X.first j) (X.second j) p)).trans (by
      rw [Finset.abs_prod];exact (Finset.prod_le_prod (fun _ _=>abs_nonneg _) bound).trans_eq (by rw [Finset.prod_const];rfl) : |∏p∈P,(model E).actual (X.first j) (X.second j) p|≤(weightBound E.H)^P.card)
    apply (conditional j P pGrid pSize).trans
    rw [show b=weightBound E.H/(n:ℚ) from rfl,div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left prod (by norm_num)) (by positivity)
  unfold mixed
  have pay:=Finset.sum_le_sum (s:=X.atoms) (f:=fun j=>X.law.mass j*event (oldUnion X j) A*(last j).average (fun V=>event V P))
    (fun j _=>mul_le_mul_of_nonneg_left (each j) (mul_nonneg (X.law.nonneg j) (nonnegative_event ..)))
  rw [←Finset.sum_mul] at pay
  have old:=old_spread_twenty E w A aSize
  exact pay.trans ((mul_le_mul_of_nonneg_right old (by positivity : 0≤2*b^P.card)).trans_eq (by dsimp [b];ring))

theorem coarse_four {c n} (E : Construction c n) (w : MomentPaperWindow E) (last : LastLayer E)
    (cond : ConditionalSpread E last) (Z : Finset Site) (gridZ : Z⊆grid n) (size : Z.card≤4) :
    let K:=max (2*SecondGraph.W E.H) (weightBound E.H)
    (unionLaw E last).average (fun S=>event S Z)≤8*((2*K)/(n:ℚ))^Z.card:=by
  intro K
  have np : (0:ℚ)<n:=by exact_mod_cast (show 0<n from E.positive)
  have wp : 0≤weightBound E.H:=by unfold weightBound;positivity
  have op : 0≤2*SecondGraph.W E.H:=by unfold SecondGraph.W;positivity
  have kp : 0≤K:=wp.trans (le_max_right ..)
  have each (P) (mem : P∈Z.powerset) : mixed E last (Z\P) P≤8*(K/(n:ℚ))^Z.card:=by
    have inc:=Finset.mem_powerset.mp mem
    have s1:=(Finset.card_le_card (Finset.sdiff_subset (s:=Z) (t:=P))).trans size
    have s2:=(Finset.card_le_card inc).trans size
    have h:=mixed_coarse E w last cond (Z\P) P (s1.trans (by decide)) (inc.trans gridZ) s2
    have left:=pow_le_pow_left₀ (div_nonneg op np.le) (div_le_div_of_nonneg_right (le_max_left (2*SecondGraph.W E.H) (weightBound E.H)) np.le) (Z\P).card
    have right:=pow_le_pow_left₀ (div_nonneg wp np.le) (div_le_div_of_nonneg_right (le_max_right (2*SecondGraph.W E.H) (weightBound E.H)) np.le) P.card
    apply h.trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul left right (pow_nonneg (div_nonneg wp np.le) _) (pow_nonneg (div_nonneg kp np.le) _)) (by norm_num : (0:ℚ)≤8)).trans_eq
    rw [←pow_add,Finset.card_sdiff_add_card_eq_card inc]
  apply (union_by_labels E last Z).trans ((Finset.sum_le_sum each).trans_eq ?_)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  rw [show 2*K/(n:ℚ)=2*(K/(n:ℚ)) by ring,mul_pow];ring

end
end NoFourCircle.ThirdLayer.ThirdSpread
