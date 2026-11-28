import NoFourOnACircleV3_2_SharedTrialResponse
import NoFourOnACircleV3_2_MovingTableWitness

/-! # Repeated vacancy tests issued at one root of a regular table -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy MomentVacancy
open RegularDensity
open PaperScale FrozenLine TwoColourPopulation RootTestVariance FixedOrder SquareReference LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable

theorem hasSite_mem {tag r z} (h : hasSite tag r z) : z∈recordSites r := by
  cases tag
  · exact List.mem_append_left _ (Option.mem_toList.mpr h)
  · exact List.mem_append_right _ (Option.mem_toList.mpr h)

theorem hasSite_labelled {r n p q U V} (F : @Table r n p q U V) (x : Site) (i : Index r) (tag : Bool) (z : Site)
    (hit : hasSite tag (readLine F x i) z) : labelled F tag z := by
  by_cases hk:key x i∈merged p q U V
  · let k:Slots p q U V:=⟨key x i,hk⟩
    rw [readLine,dif_pos hk] at hit
    change hasSite tag (siteRecord (F k)) z at hit
    refine ⟨k,?_⟩
    cases e:(F k).1 <;> cases f:(F k).2 <;> cases tag <;> simp_all [hasSite,hasLabel,siteRecord,unpackRecord]
  · cases tag <;> simp [readLine,hk,hasSite,unpackRecord] at hit

set_option maxHeartbeats 1400000 in
theorem regular_no_diagonal {n p q U V} (P F : @Table (R n) n p q U V)
    (reg : regular (demands n p q U V P) F) (z : Site) (a : labelled F false z) (b : labelled F true z) : False :=by
  let r:=demands n p q U V P
  let bs:=patternBlocks r F
  obtain ⟨i,x,f,ex⟩:=a;obtain ⟨j,y,g,ey⟩:=b
  change (F i).1=some x at f
  change (F j).2=some y at g
  have eq : x.val=y.val:=congrArg point (ex.trans ey.symm)
  have blockMem (k : Slots p q U V) : @block n (r k) (F k)∈bs:=List.mem_map.mpr ⟨k,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
  have first : x.val∈(totalFirst bs).toFinset:=List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨@block n (r i) (F i),blockMem i,by simp [block,points,f]⟩)
  have second : y.val∈(totalSecond bs).toFinset:=List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨@block n (r j) (F j),blockMem j,by simp [block,points,g]⟩)
  exact Finset.disjoint_left.mp reg.2.2.1.1 first (eq.symm ▸second)

/-- A pair of equal queries at a common root has the same direction,
partner and label, unless the entire positive table is irregular. Thus
a selected family without repeated tickets never incurs a new loss here. -/
theorem same_root_trials {c n p q U V} (E : Construction c n) (P F : @Table (R n) n p q U V)
    (x z w : Site) (i j : Index (R n)) (a b : Bool) (ne : z≠x)
    (first : hasSite a (readLine F x i) z) (second : hasSite b (readLine F x j) w)
    (axis : ProbeGraph.axisOf x z=ProbeGraph.axisOf x w) :
    z=w ∧ i=j ∧ (a=b ∨ ¬regular (demands n p q U V P) F) :=by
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
end NoFourCircle.ThirdLayer.MergedRootLines
