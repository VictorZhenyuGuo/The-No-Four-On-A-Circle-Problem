import NoFourOnACircleV3_3_HostSharpRootBudget
import NoFourOnACircleV3_3_HostThirdCancellation

/-! # A uniform four-point inclusion bound for the full three-colour population -/
namespace NoFourCircle.ThirdLayer.HostThirdSpread
open ThirdSpread HostMergedRootLines BandwidthImplementation TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy FixedOrder PopulationTransfer JointPattern JointPattern.History
open JointPattern.Grid SpecialProjection
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 2400
set_option maxRecDepth 6000

def rootCap : ℚ:=(2:ℚ)^513*9^4
def mixedCap : ℚ:=2*rootCap^4*rowBudget
def ordinaryCap : ℚ:=16*mixedCap

private theorem cap_ge : 1≤rootCap:=(by norm_num [rootCap])

theorem product_roots {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E)) (P : Finset Site) (box : P⊆grid n) (j : E.population.Ω) :
    (∏p∈P,(HostTransfer.modelData E).masked (HostTransfer.first E j) (HostTransfer.second E j) p)≤rootCap^P.card*((rootRows E P).map (fun r=>r.value (HostTransfer.oldUnion E j))).prod:=by
  let m:=(HostTransfer.modelData E).model
  let D:=HostTransfer.oldUnion E j
  let V (p : Site) (e : Dir):=(keyRow E (p,e)).value D
  have one (p) (hp:p∈P) : |(HostTransfer.modelData E).masked (HostTransfer.first E j) (HostTransfer.second E j) p|≤rootCap*∏e∈fourDirections.toFinset,V p e:=by
    apply (physical_kernel_product E w load p (box hp) j).trans_eq
    congr 1
    have perm:=((HostThird.model_special_order (HostTransfer.modelData E) E.window.positiveR).map (fun d=>markedLine m n D d p)).prod_eq
    apply perm.trans
    change ((fourDirections.map (fun e=>loc (dir e))).map (fun d=>markedLine m n D d p)).prod=_
    rw [List.map_map]
    exact (List.prod_toFinset (V p) (show fourDirections.Nodup by decide)).symm
  apply (le_abs_self _).trans
  rw [Finset.abs_prod]
  apply (Finset.prod_le_prod (fun _ _=>abs_nonneg _) one).trans_eq
  rw [Finset.prod_mul_distrib,Finset.prod_const];congr 1
  rw [←Finset.prod_product']
  change (∏p∈rowKeys P,V p.1 p.2)=_
  unfold rootRows;rw [List.map_map]
  simpa only [Finset.toList_toFinset] using (List.prod_toFinset (fun t : MarkKey=>V t.1 t.2) (rowKeys P).nodup_toList)

theorem mixed_ordinary {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 20≤R n) (loss : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ))
    (last : LastLayer E) (cond : ConditionalSpread E last)
    (A P : Finset Site) (box : A∪P⊆grid n) (dis : Disjoint A P) (size : (A∪P).card≤4) (safe : nonSpecial (A∪P)) :
    mixed E last A P≤mixedCap/(n:ℚ)^(A∪P).card:=by
  let v (j:E.population.Ω):=((rootRows E P).map (fun r=>r.value (HostTransfer.oldUnion E j))).prod
  have row:=row_budget E law w rank loss A P box dis size safe
  have hn : 0<(n:ℚ):=by exact_mod_cast E.positive
  have cc:=Finset.card_union_of_disjoint dis
  have p4 : P.card≤4:=by omega
  have each (j : E.population.Ω) : (last j).average (fun V=>event V P)≤(2*rootCap^P.card/(n:ℚ)^P.card)*v j:=by
    apply (cond j P (Finset.subset_union_right.trans box) p4).trans
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (product_roots E w load P (Finset.subset_union_right.trans box) j) (by norm_num : (0:ℚ)≤2)) (pow_nonneg hn.le _)).trans_eq
    dsimp only [v];ring
  let weight (j:E.population.Ω):=E.population.mass j*event (HostTransfer.oldUnion E j) A
  have w0 (j):0≤weight j:=mul_nonneg (E.population.nonneg j) (by unfold event;split <;> norm_num)
  have pay:=Finset.sum_le_sum (s:=(HostTransfer.atoms E)) (fun j _=>mul_le_mul_of_nonneg_left (each j) (w0 j))
  change mixed E last A P≤_
  apply pay.trans
  have sol : (∑j∈(HostTransfer.atoms E),weight j*((2*rootCap^P.card/(n:ℚ)^P.card)*v j))=
      (2*rootCap^P.card/(n:ℚ)^P.card)*(∑j∈(HostTransfer.atoms E),weight j*v j):=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro _ _;ring
  rw [sol]
  have lower : (∑j∈(HostTransfer.atoms E),weight j*v j)≤rowBudget/(n:ℚ)^A.card:=by
    apply (le_div_iff₀ (pow_pos hn _)).mpr
    rw [mul_comm];exact row
  have cp:=zero_le_one.trans cap_ge
  have scalep : 0≤2*rootCap^P.card/(n:ℚ)^P.card:=div_nonneg (mul_nonneg (by norm_num) (pow_nonneg cp _)) (pow_nonneg hn.le _)
  apply (mul_le_mul_of_nonneg_left lower scalep).trans
  rw [cc,pow_add,div_mul_div_comm,mul_comm ((n:ℚ)^P.card) ((n:ℚ)^A.card)]
  have tc:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ cap_ge p4) (by norm_num : (0:ℚ)≤2)) (by norm_num [rowBudget] : 0≤rowBudget)
  apply (div_le_div_of_nonneg_right tc (by positivity : 0≤(n:ℚ)^A.card*n^P.card)).trans_eq
  rfl

theorem ordinary_four {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 20≤R n) (loss : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ))
    (last : LastLayer E) (cond : ConditionalSpread E last) (Z : Finset Site) (box : Z⊆grid n) (size : Z.card≤4) (safe : nonSpecial Z) :
    (unionLaw E last).average (fun S=>event S Z)≤ordinaryCap/(n:ℚ)^Z.card:=by
  have lifts (P) (hp:P∈Z.powerset):mixed E last (Z\P) P≤mixedCap/(n:ℚ)^Z.card:=by
    have eq:=Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hp)
    simpa only [eq] using mixed_ordinary E law w load rank loss last cond (Z\P) P (by rw [eq];exact box) (Finset.sdiff_disjoint) (by rw [eq];exact size) (by rw [eq];exact safe)
  apply (union_by_labels E last Z).trans ((Finset.sum_le_sum lifts).trans ?_)
  simp only [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have pw:=(pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) size)
  have p0:0≤mixedCap:=by unfold mixedCap rootCap rowBudget;positivity
  exact (mul_le_mul_of_nonneg_right pw (div_nonneg p0 (pow_nonneg (Nat.cast_nonneg _) _))).trans_eq (by unfold ordinaryCap;ring)

end
end NoFourCircle.ThirdLayer.HostThirdSpread
