import NoFourOnACircleV3_3_HostSharedTrialResponse
import NoFourOnACircleV3_3_HostMovingGeometry
import NoFourOnACircleV3_2_SameRootTrials

/-! # Repeated vacancy tests issued at one root of a regular table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy MomentVacancy
open HostRegularDensity
open PaperScale HostFrozenLine TwoColourPopulation RootTestVariance FixedOrder SquareReference LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable

theorem hasSite_mem {tag r z} (h : hasSite tag r z) : z∈recordSites r := by
  cases tag
  · exact List.mem_append_left _ (Option.mem_toList.mpr h)
  · exact List.mem_append_right _ (Option.mem_toList.mpr h)

theorem labelled_iff {r n host p q U V} (F : @Table r n host p q U V) (tag : Bool) (z : Site) :
    labelled F tag z ↔ ∃k : Slots p q U V,∃u : carrier n host p q U k.val,hasLabel tag (F k) u ∧ loc u.val=z := by
  constructor
  · rintro ⟨k,u,h,eq⟩
    cases a:(F k).1 <;> cases b:(F k).2 <;> cases tag <;>
      simp only [MergedRootLines.hasLabel,ambientTable,a,b,Bool.false_eq_true,ite_false,ite_true,Option.map_none,Option.map_some,reduceCtorEq,Option.some.injEq] at h <;> first | contradiction | (subst u; exact ⟨k,_,by assumption,eq⟩)
  · rintro ⟨k,u,h,eq⟩
    refine ⟨k,HostFrozenLine.Geometry.point u,?_,eq⟩
    cases tag <;> simpa [MergedRootLines.hasLabel,ambientTable] using congrArg (Option.map HostFrozenLine.Geometry.point) h

theorem hasSite_labelled {r n host p q U V} (F : @Table r n host p q U V) (x : Site) (i : Index r) (tag : Bool) (z : Site)
    (hit : hasSite tag (readLine F x i) z) : labelled F tag z := by
  exact MergedRootLines.hasSite_labelled (ambientTable F) x i tag z (by simpa only [ambient_read] using hit)

set_option maxHeartbeats 1400000 in
theorem regular_no_diagonal {n host p q U V} (P F : @Table (R n) n host p q U V)
    (reg : regular (demands n host p q U V P) F) (z : Site) (a : labelled F false z) (b : labelled F true z) : False :=by
  let r:=demands n host p q U V P
  let bs:=patternBlocks r F
  obtain ⟨i,x,f,ex⟩:=(labelled_iff F false z).mp a;obtain ⟨j,y,g,ey⟩:=(labelled_iff F true z).mp b
  change (F i).1=some x at f
  change (F j).2=some y at g
  have eq : x.val=y.val:=congrArg point (ex.trans ey.symm)
  have blockMem (k : Slots p q U V) : @block n host (r k) (F k)∈bs:=List.mem_map.mpr ⟨k,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
  have first : x.val∈(totalFirst bs).toFinset:=List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨@block n host (r i) (F i),blockMem i,by simp [block,points,f]⟩)
  have second : y.val∈(totalSecond bs).toFinset:=List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨@block n host (r j) (F j),blockMem j,by simp [block,points,g]⟩)
  exact Finset.disjoint_left.mp reg.2.2.1.1 first (eq.symm ▸second)

/-- A pair of equal queries at a common root has the same direction,
partner and label, unless the entire positive table is irregular. Thus
a selected family without repeated tickets never incurs a new loss here. -/
theorem same_root_trials {c n host p q U V} (E : HostPopulation.Construction c n host) (P F : @Table (R n) n host p q U V)
    (x z w : Site) (i j : Index (R n)) (a b : Bool) (ne : z≠x)
    (first : hasSite a (readLine F x i) z) (second : hasSite b (readLine F x j) w)
    (axis : ProbeGraph.axisOf x z=ProbeGraph.axisOf x w) :
    z=w ∧ i=j ∧ (a=b ∨ ¬regular (demands n host p q U V P) F) :=by
  obtain rfl:=ProbeGraph.opposite_unique axis
  obtain rfl:=along_unique ne.symm (read_mark E F x i z (hasSite_mem first)).2 (read_mark E F x j z (hasSite_mem second)).2
  refine ⟨rfl,rfl,?_⟩
  by_cases eq:a=b
  · exact Or.inl eq
  apply Or.inr;intro reg
  have l:=hasSite_labelled F x i a z first
  have h:=hasSite_labelled F x i b z second
  cases a <;> cases b
  · exact eq rfl
  · exact regular_no_diagonal P F reg z l h
  · exact regular_no_diagonal P F reg z h l
  · exact eq rfl

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
