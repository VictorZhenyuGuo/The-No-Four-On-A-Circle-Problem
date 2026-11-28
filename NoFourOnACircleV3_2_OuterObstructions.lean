import NoFourOnACircleV3_2_CleanGatedComparison

namespace NoFourCircle.FrozenLine.Local
open RootTestGeometry FirstSource TwoColourPopulation PaperScale RegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

def fill {ι : Type*} {n} (r : ι→Demand n) (u : ∀i,Entry (r i)) (i : ι) : Demand n :=
  ⟨(r i).d,(r i).p,(u i).1,(u i).2⟩

/-- A newly inconsistent complete positive table has either an internal
two-label diagonal or one of the original geometric witnesses. The positive
point at a crossing need appear in only one of the two records. -/
theorem positive_obstruction {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz) (C : CleanDemands r)
    (u : ∀k,Entry (r k)) (pos : coefficient r u≠0) (broken : ¬CleanDemands (fill r u)) :
    (∃i,u∈meet r i i false true) ∨ ∃g∈cases r nz,∃w∈g.witnesses,w⊆needed r u:=by
  let D:=fill r u
  by_cases obs : obstruction r u
  · exact classified_from_obstruction r nz (from_demands r nz C) u pos obs
  have nc : ¬∀i j,i≠j→∀x∈supp D i,x∈supp D j→loc x∉desired D:=by
    intro good
    apply broken
    exact ⟨C.distinctLines,good,obs⟩
  push_neg at nc
  obtain ⟨i,j,ij,x,ix,jx,pin⟩:=nc
  have fresh:=C.freeIntersections i j ij x ix jx
  have tr:=((from_demands r nz C).different i j ij).resolve_right (fun h=>Finset.disjoint_left.mp h ix jx)
  exact Or.inr ⟨crossing r i j,cross_case ..,{loc x},cross_in r i j tr x ix jx fresh,Finset.singleton_subset_iff.mpr pin⟩

theorem positive_obstruction_budget {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n)
    (hd : ∀k,(r k).d∈dirs (R n)) (C : CleanDemands r) (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1)
    (rank : 2*Fintype.card ι≤R n) (Y : Finset (∀k,Entry (r k))) (pos : ∀u∈Y,coefficient r u≠0)
    (broken : ∀u∈Y,¬CleanDemands (fill r u)) :
    let m:=Fintype.card ι;let s:=prescribed r;let d:=(SecondGeometry.directions (R n)).card
    ∑u∈Y,pairWeight E r u ≤ ((m+familyCount m s d:ℕ):ℚ)*((actualRate E.H m s+referenceRate E.H m)/(n:ℚ)^(s+1)):=by
  intro m s d
  let nz k:=dirs_nonzero _ (hd k)
  have sized:=demand_size r E.window.positiveR C
  have cap : (desired r).card+4≤(B n)^10001:=by
    have p:=E.window.positiveR;have h:=E.window.rank
    have sr:=(all_orders r (prescribedEntry r));have same : arity r (prescribedEntry r)=s:=dimension r _
    have b : R n+4≤B n:=by nlinarith [Nat.one_le_pow 2 (R n) p]
    exact (by omega : (desired r).card+4≤B n).trans (Nat.le_self_pow (by decide : 10001≠0) _)
  have v:=covered_budget E r hd ai bi sized cap (diagonal_clean r C) (cases r nz) Y pos
    (fun u hu=>positive_obstruction r nz C u (pos u hu) (broken u hu))
  apply v.trans
  have b:=cases_count r nz;dsimp only at b;rw [sized] at b
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left b m)
  have hh:=E.width;unfold actualRate referenceRate SecondGraph.W;positivity

end
end NoFourCircle.FrozenLine.Local
