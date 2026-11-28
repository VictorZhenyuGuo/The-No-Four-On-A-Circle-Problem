import NoFourOnACircleV3_3_HostTrialRootProducts

/-! # From the geometric line integral to the manuscript's retained reference products -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

def selectedMass {c n host} (E : HostPopulation.Construction c n host) (p : Site) (b : Direction) (T : List (Selector (R n))) (i : Index (R n)) :=
  let d:=direction (R n) i
  if keepForced b d then (1:ℚ) else
    (if testLabel T (key p i) false then HostThird.referenceSlot (HostTransfer.modelData E) ⟨p,d,false⟩ else 1)*
    (if testLabel T (key p i) true then HostThird.referenceSlot (HostTransfer.modelData E) ⟨p,d,true⟩ else 1)

private theorem nibble_prod (xs : List ℚ) : Nibble.product xs=xs.prod := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [Nibble.product,ih]

/-- The retained part is exactly the root reference with one labelled
partner, including the original denominator. The other factors are the
selected ordinary obstruction masses. -/
theorem normalized_root_mean {c n host} (E : HostPopulation.Construction c n host) (p : Site) (i : Index (R n)) (v : Site) (tag : Bool)
    (T : List (Selector (R n))) (U : Finset (Index (R n))) (incl : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈U) :
    let own:=direction (R n) i
    ((2*(HostTransfer.modelData E).model.G p)⁻¹)*(∏j : U,scalarRole E p i v tag own T j.val)=
      ((if tag then E.β else E.α)/n)*retainedReference (HostTransfer.modelData E).model p (.partner own tag v) own*(∏j : U,selectedMass E p own T j.val) := by
  intro own
  let D:=indexes (R n) (keepForced own)
  let A:=(if tag then E.β else E.α)/(n:ℚ)
  let H (j : Index (R n)):=policyFactor (HostTransfer.modelData E).model p (.partner own tag v) (direction (R n) j)
  have iffD (j : Index (R n)) : j∈D ↔keepForced own (direction (R n) j)=true :=by simp [D,indexes]
  have atOwn : keepForced own (direction (R n) i)=true:=by simp [own,keepForced]
  have contains:=incl i ((iffD i).mpr atOwn)
  have inj : Function.Injective (direction (R n)):=List.nodup_iff_injective_get.mp (Finset.nodup_toList _)
  have split (j : Index (R n)) : scalarRole E p i v tag own T j = (if j=i then A else 1)*(if j∈D then H j else 1)*selectedMass E p own T j :=by
    by_cases hit:j=i
    · subst j;simp [scalarRole,selectedMass,atOwn,A,H,policyFactor,(iffD i).mpr atOwn,own]
    · have dir : direction (R n) j≠own:=fun h=>hit (inj h)
      by_cases kept:keepForced own (direction (R n) j)=true <;> simp [scalarRole,selectedMass,hit,H,policyFactor,dir,iffD,kept]
  rw [Finset.prod_coe_sort U (scalarRole E p i v tag own T),Finset.prod_coe_sort U (selectedMass E p own T)]
  simp_rw [split]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_ite_eq_of_mem' U i (fun _=>A) contains]
  have same : U.filter (fun j=>j∈D)=D.toFinset :=by ext j;simp only [Finset.mem_filter,List.mem_toFinset];exact and_iff_right_of_imp (incl j)
  have nd : D.Nodup:=(List.nodup_finRange _).filter _
  rw [←Finset.prod_filter,same,List.prod_toFinset H nd]
  have eq : retainedReference (HostTransfer.modelData E).model p (.partner own tag v) own=(D.map H).prod/(2*(HostTransfer.modelData E).model.G p) :=by
    change Nibble.product (((inventory (R n)).filter (keepForced own)).map (policyFactor (HostTransfer.modelData E).model p (.partner own tag v)))/_=_
    rw [←index_directions,nibble_prod,List.map_map];rfl
  rw [eq]
  dsimp only [A];ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
