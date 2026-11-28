import NoFourOnACircleV3_3_HostPhysicalMergedTable
import NoFourOnACircleV3_3_HostGatedRecords
import NoFourOnACircleV3_2_RootTableIntegral

/-! # Exact disintegration of actual host observables over the merged table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance
noncomputable section
attribute [local instance] Classical.propDecidable
export MergedRootLines (entry_gate hasLabel)

/-- The axes may depend on every complete record in the assignment;
independence of labels or of root statistics is never assumed here.
This exact disintegration supplies the concrete entrance into the signed
frozen-record estimate for both roots. -/
theorem table_expectation {c n host} (E : HostPopulation.Construction c n host) (p q : Site) (U V : Finset (Index (R n)))
    (weight : Table n host p q U V→ℚ) (axes : Table n host p q U V→Finset Axis) :
    let actual:=physicalTable E p q U V
    (∑j∈HostTransfer.atoms E,(E.population.mass j*weight (actual j))*∏a∈axes (actual j),vacancy (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j) a) =
      ∑F : Table n host p q U V,weight F*recordVacancy E (demands n host p q U V F) (axes F) := by
  intro actual
  let v (j : E.population.Ω) (F : Table n host p q U V):=∏a∈axes F,vacancy (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j) a
  have expand (F : Table n host p q U V) :
      recordVacancy E (demands n host p q U V F) (axes F)=∑j∈HostTransfer.atoms E,(E.population.mass j*v j F)*(if F=actual j then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    change (E.population.mass j*v j F)*(∏k,if (F k).1=(actual j k).1 ∧ (F k).2=(actual j k).2 then (1:ℚ) else 0)=_
    exact congrArg (fun z=>(E.population.mass j*v j F)*z) (entry_gate F (actual j))
  simp_rw [expand,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (actual j)]
  · simp [v];ring
  · intro F _ diff;rw [if_neg diff,mul_zero,mul_zero]
  · exact fun h=>(h (Finset.mem_univ _)).elim

def markAt {r n host} (p q x : Site) (U V : Finset (Index r)) (i : Index r)
    (hk : key x i∈merged p q U V) (u : Site) (ug : u∈grid n) (uh : point u∈host)
    (along : aligned (direction r i) x u=true) : carrier n host p q U (key x i) :=
  ⟨point u,List.mem_toFinset.mpr ((HostKernel.mem_line ..).mpr ⟨grid_point ug,by
    have same:=congrArg Prod.snd (canonical_key p q U V _ hk)
    change intercept (direction r i) (pivot p q U (key x i))=intercept (direction r i) x at same
    exact of_decide_eq_true ((intercept_iff ..).mp (same.trans ((intercept_iff ..).mpr along))),uh⟩)⟩

theorem compulsory_label {c n host} (E : HostPopulation.Construction c n host) (p q x : Site)
    (U V : Finset (Index (R n))) (i : Index (R n)) (hk : key x i∈merged p q U V)
    (u : Site) (ug : u∈grid n) (uh : point u∈host) (along : aligned (direction (R n) i) x u=true)
    (second : Bool) (j : E.population.Ω) :
    hasLabel second (physicalTable E p q U V j ⟨key x i,hk⟩) (markAt p q x U V i hk u ug uh along) ↔
      u∈if second then HostTransfer.second E j else HostTransfer.first E j := by
  let y:=markAt p q x U V i hk u ug uh along
  have h:=HostFrozenLine.observed_hits E (point (direction (R n) i)) (point (pivot p q U (key x i)))
    (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩) j y
  have mem (S : List GridPoint) : point u∈S ↔ u∈S.map loc := by
    constructor
    · intro inS;exact List.mem_map.mpr ⟨point u,inS,rfl⟩
    · rintro hi;obtain ⟨w,hw,eq⟩:=List.mem_map.mp hi; exact congrArg point eq ▸hw
  cases second
  · exact h.1.trans (mem _)
  · exact h.2.trans (mem _)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
