import NoFourOnACircleV3_3_HostCleanGatedComparison
import NoFourOnACircleV3_2_OuterObstructions

namespace NoFourCircle.HostFrozenLine.Local
open RootTestGeometry FirstSource TwoColourPopulation PaperScale HostRegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

def fill {ι : Type*} {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) (i : ι) : Demand n host :=
  ⟨(r i).d,(r i).p,(u i).1,(u i).2⟩

theorem clean_of_ambient {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host)
    (C : FrozenLine.Local.CleanDemands (Geometry.family r)) : CleanDemands r := by
  refine ⟨C.distinctLines,?_,?_⟩
  · intro i j ij x ix jx pin
    have old (k) (hx : x∈supp r k) : x∈FrozenLine.Local.supp (Geometry.family r) k :=
      (Geometry.point ⟨x,hx⟩).property
    exact C.freeIntersections i j ij x (old i ix) (old j jx) (by simpa using pin)
  · simpa only [Geometry.prescribed_entries,Geometry.obstruction_entries] using C.positiveMarks

/-- The complete host table has exactly the same geometric witnesses
when the carrier is enlarged to the ambient lattice. -/
theorem positive_obstruction {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (nz) (C : CleanDemands r)
    (u : ∀k,Entry (r k)) (pos : coefficient r u≠0) (broken : ¬CleanDemands (fill r u)) :
    (∃i,u∈meet r i i false true) ∨ ∃g∈cases r nz,∃w∈g.witnesses,w⊆needed r u := by
  have wrong : ¬FrozenLine.Local.CleanDemands (FrozenLine.Local.fill (Geometry.family r) (Geometry.entries u)) := by
    intro h
    exact broken (clean_of_ambient (fill r u) h)
  have positive : FrozenLine.coefficient (Geometry.family r) (Geometry.entries u)≠0 := by simpa using pos
  rcases FrozenLine.Local.positive_obstruction (Geometry.family r) nz (ambient_clean r C)
      (Geometry.entries u) positive wrong with ⟨i,hi⟩|⟨g,hg,w,hw,sub⟩
  · left
    obtain ⟨_,_,_,x,hx,hy⟩:=Finset.mem_filter.mp hi
    have old : x∈points (u i).1 := by simpa only [Geometry.entries,Geometry.marks_entry] using hx
    have new : x∈points (u i).2 := by simpa only [Geometry.entries,Geometry.marks_entry] using hy
    have bad : ¬regular r u := by
      intro good
      have inside : block (u i) ∈ patternBlocks r u := List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
      exact Finset.disjoint_left.mp good.2.2.1.1
        (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨block (u i),inside,old⟩))
        (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨block (u i),inside,new⟩))
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos,bad,x,old,new⟩⟩
  · right
    refine ⟨_,List.mem_map.mpr ⟨g,hg,rfl⟩,w,hw,?_⟩
    simpa only [Geometry.needed_entries] using sub

theorem positive_obstruction_budget {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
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
end NoFourCircle.HostFrozenLine.Local
