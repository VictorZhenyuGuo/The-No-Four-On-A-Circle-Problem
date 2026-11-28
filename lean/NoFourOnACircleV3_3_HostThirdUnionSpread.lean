import NoFourOnACircleV3_3_HostPaperFirstMoments
import NoFourOnACircleV3_3_HostThirdExperiment
import NoFourOnACircleV3_3_HostSpread

/-! # Finite conditional union estimates for the physical three-layer law -/
namespace NoFourCircle.ThirdLayer.HostThirdSpread
open HostMergedRootLines FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation JointPattern JointPattern.History
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

export HostThird (LastLayer unionLaw ConditionalSpread weightBound)

def mixed {c n host} (E : HostPopulation.Construction c n host) (last : LastLayer E) (A P : Finset Site) :=
  ∑j∈HostTransfer.atoms E,E.population.mass j*event (HostTransfer.oldUnion E j) A*(last j).average (fun S=>event S P)

private theorem nonnegative_event (A B : Finset Site) : 0≤event A B:=by unfold event;split <;> norm_num

theorem union_by_labels {c n host} (E : HostPopulation.Construction c n host) (last : LastLayer E) (Z : Finset Site) :
    (unionLaw E last).average (fun S=>event S Z)≤∑P∈Z.powerset,mixed E last (Z\P) P:=by
  let val j:=E.population.mass j*(last j).average (fun V=>event (HostTransfer.oldUnion E j∪V) Z)
  have law : (unionLaw E last).average (fun S=>event S Z)=∑j∈HostTransfer.atoms E,val j:=by
    change (∑ij : Σj : E.population.Ω,(last j).Ω,E.population.mass ij.1*(last ij.1).mass ij.2*event (HostTransfer.oldUnion E ij.1∪(last ij.1).outcome ij.2) Z)=_
    rw [Fintype.sum_sigma]
    change _=∑j∈Finset.univ.filter (fun j=>0<E.population.mass j),val j
    rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro j _
    by_cases pos : 0<E.population.mass j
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
  rw [Finset.sum_comm];apply Finset.sum_le_sum;intro j _
  unfold val Population.average
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum;intro l _
  have q:=mul_le_mul_of_nonneg_left (each (HostTransfer.oldUnion E j) ((last j).outcome l)) (mul_nonneg (E.population.nonneg j) ((last j).nonneg l))
  rw [Finset.mul_sum] at q
  apply le_trans _ (q.trans_eq ?_)
  · apply le_of_eq;ring
  · apply Finset.sum_congr rfl;intro P _;ring

theorem old_spread_twenty {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E)
    (A : Finset Site) (size : A.card≤80) :
      JointPattern.marginal (HostTransfer.atoms E) E.population.mass (HostTransfer.oldUnion E) A≤4*(2*SecondGraph.W E.H/(n:ℚ))^A.card:=by
  have hs : 0≤E.σ:=by exact_mod_cast (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/20):ℝ)).trans E.slack.1
  have np : (0:ℚ)<n:=by exact_mod_cast E.positive
  have ml : 0≤E.μ:=nonneg_of_mul_nonneg_right w.first.1 np
  have big : 80≤(B n)^10001:=by
    have base : 2≤B n:=by have z:=E.window.base;omega
    have low : 80≤(B n)^7:=(by decide : 80≤2^7).trans (Nat.pow_le_pow_left base 7)
    exact low.trans (pow_le_pow_right₀ (by omega) (by decide))
  exact HostTransfer.old_union_spread E ml w.first.2 hs A (size.trans big) (size.trans big)

theorem mixed_coarse {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E)) (last : LastLayer E)
    (conditional : ConditionalSpread E last) (A P : Finset Site) (aSize : A.card≤80) (pGrid : P⊆grid n) (pSize : P.card≤4) :
    mixed E last A P≤8*(2*SecondGraph.W E.H/(n:ℚ))^A.card*(weightBound E.H/(n:ℚ))^P.card:=by
  let b:=weightBound E.H/(n:ℚ)
  have zero : 0≤weightBound E.H:=by dsimp [weightBound];positivity
  have b0 : 0≤b:=div_nonneg zero (Nat.cast_nonneg _)
  have each (j) : (last j).average (fun V=>event V P)≤2*b^P.card:=by
    have bound (p : Site) (_hp : p∈P) : |(HostTransfer.modelData E).masked (HostTransfer.first E j) (HostTransfer.second E j) p|≤weightBound E.H:=by
      unfold HostThird.Data.masked
      split
      · have b:=HostThird.actual_bounds (HostTransfer.modelData E) load (HostTransfer.first E j) (HostTransfer.second E j) p ‹_›
        rw [abs_of_nonneg b.1];exact b.2
      · simp only [abs_zero];exact zero
    have prod := (le_abs_self (∏p∈P,(HostTransfer.modelData E).masked (HostTransfer.first E j) (HostTransfer.second E j) p)).trans (by
      rw [Finset.abs_prod];exact (Finset.prod_le_prod (fun _ _=>abs_nonneg _) bound).trans_eq (by rw [Finset.prod_const]) : |∏p∈P,(HostTransfer.modelData E).masked (HostTransfer.first E j) (HostTransfer.second E j) p|≤(weightBound E.H)^P.card)
    apply (conditional j P pGrid pSize).trans
    rw [show b=weightBound E.H/(n:ℚ) from rfl,div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left prod (by norm_num)) (by positivity)
  unfold mixed
  have pay:=Finset.sum_le_sum (s:=HostTransfer.atoms E) (f:=fun j=>E.population.mass j*event (HostTransfer.oldUnion E j) A*(last j).average (fun V=>event V P))
    (fun j _=>mul_le_mul_of_nonneg_left (each j) (mul_nonneg (E.population.nonneg j) (nonnegative_event ..)))
  rw [←Finset.sum_mul] at pay
  have old:=old_spread_twenty E w A aSize
  exact pay.trans ((mul_le_mul_of_nonneg_right old (by positivity : 0≤2*b^P.card)).trans_eq (by dsimp only [b];ring))

theorem coarse_four {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E)) (last : LastLayer E)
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
    have h:=mixed_coarse E w load last cond (Z\P) P (s1.trans (by decide)) (inc.trans gridZ) s2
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
end NoFourCircle.ThirdLayer.HostThirdSpread
