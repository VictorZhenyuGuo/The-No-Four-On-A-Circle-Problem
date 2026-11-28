import NoFourOnACircleV3_3_HostFrozenPairIntegral
import NoFourOnACircleV3_2_PaperRecordEncoding

/-! # Exact conversion of the manuscript's records on every heavy line -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy HostFrozenLine PopulationTransfer
open PaperScale HostFrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

export MergedRootLines (distinctRecord)

/-- Transport to a different root on the same geometric line preserves
both possible positive labels as well as the feasibility condition. -/
theorem encode_record {r n host p q U V} (i : Index r) (keyIn : key p i∈merged p q U V) (base : Site)
    (on : aligned (direction r i) base p=true) (F : LineRecords.Record Site)
    (physical : supportedRecord ((grid n).filter (fun z=>aligned (direction r i) base z=true)) F)
    (allowed : ∀z∈frozenMarks F,point z∈host) (valid : distinctRecord F) :
    ∃v : Option (carrier n host p q U (key p i))×Option (carrier n host p q U (key p i)),
      siteRecord v=F ∧ (∀x,v.1=some x→v.2≠some x) ∧
      supportedRecord ((grid n).filter (fun z=>aligned (direction r i) p z=true)) F := by
  let L:=(grid n).filter (fun z=>aligned (direction r i) p z=true)
  have slide z (hz : z∈(grid n).filter (fun z=>aligned (direction r i) base z=true)) : z∈L:=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(intercept_iff ..).mp (((intercept_iff ..).mpr on).symm.trans ((intercept_iff ..).mpr (Finset.mem_filter.mp hz).2))⟩
  have sup : supportedRecord L F:=⟨fun z h=>slide z (physical.1 z h),fun z h=>slide z (physical.2 z h)⟩
  let cv (z : Site) (hz : z∈L) (zh : point z∈host):=markAt p q p U V i keyIn z (Finset.mem_filter.mp hz).1 zh (Finset.mem_filter.mp hz).2
  cases F with
  | empty=>exact ⟨(none,none),rfl,by simp,sup⟩
  | first z=>exact ⟨(some (cv z (sup.1 z rfl) (allowed z (by simp [frozenMarks,unpackRecord]))),none),rfl,by simp,sup⟩
  | second y=>exact ⟨(none,some (cv y (sup.2 y rfl) (allowed y (by simp [frozenMarks,unpackRecord])))),rfl,by simp,sup⟩
  | both z y=>
    let a:=cv z (sup.1 z rfl) (allowed z (by simp [frozenMarks,unpackRecord]))
    let b:=cv y (sup.2 y rfl) (allowed y (by simp [frozenMarks,unpackRecord]))
    refine ⟨(some a,some b),rfl,?_,sup⟩
    intro x ax bx
    have eq : y=z:=congrArg (fun j : carrier n host p q U (key p i)=>loc j.val) ((Option.some.inj bx).trans (Option.some.inj ax).symm)
    exact valid z rfl (congrArg some eq)

/-- Empty slot and absent mark both retain their meaning under the encoding. -/
theorem paper_members {n host d l} (v : Option (line n host d l)×Option (line n host d l)) (z : GridPoint) :
    z∈points v.1++points v.2 ↔ loc z∈frozenMarks (siteRecord v) := by
  have eq (y : GridPoint) : loc z=loc y ↔ z=y:=⟨fun h=>congrArg point h,fun h=>congrArg loc h⟩
  rcases v with ⟨a,b⟩;cases a <;> cases b <;> simp [points,siteRecord,frozenMarks,unpackRecord,eq,or_comm]

theorem feasible_marks {n host d l} (v : Option (line n host d l)×Option (line n host d l)) (valid : ∀u,v.1=some u→v.2≠some u) :
    ∀x∈points v.1,x∉points v.2 := by
  intro x h g
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
  obtain ⟨v',hv,eq⟩:=List.mem_map.mp g
  exact valid u (Option.mem_toList.mp hu) ((Option.mem_toList.mp hv).trans (congrArg some (Subtype.ext eq)))

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
