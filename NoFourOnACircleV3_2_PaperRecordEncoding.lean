import NoFourOnACircleV3_2_FrozenPairIntegral

/-! # Exact conversion of the manuscript's records on every heavy line -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy FrozenLine PopulationTransfer
open PaperScale FrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

def distinctRecord (F : LineRecords.Record Site) : Prop :=
  ∀z,(unpackRecord F).1=some z→(unpackRecord F).2≠some z

/-- Transport to a different root on the same geometric line preserves
both possible positive labels as well as the feasibility condition. -/
theorem encode_record {r n p q U V} (i : Index r) (keyIn : key p i∈merged p q U V) (base : Site)
    (on : aligned (direction r i) base p=true) (F : LineRecords.Record Site)
    (physical : supportedRecord ((grid n).filter (fun z=>aligned (direction r i) base z=true)) F)
    (valid : distinctRecord F) :
    ∃v : Option (carrier n p q U (key p i))×Option (carrier n p q U (key p i)),
      siteRecord v=F ∧ (∀x,v.1=some x→v.2≠some x) ∧
      supportedRecord ((grid n).filter (fun z=>aligned (direction r i) p z=true)) F := by
  let L:=(grid n).filter (fun z=>aligned (direction r i) p z=true)
  have slide z (hz : z∈(grid n).filter (fun z=>aligned (direction r i) base z=true)) : z∈L:=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(intercept_iff ..).mp (((intercept_iff ..).mpr on).symm.trans ((intercept_iff ..).mpr (Finset.mem_filter.mp hz).2))⟩
  have sup : supportedRecord L F:=⟨fun z h=>slide z (physical.1 z h),fun z h=>slide z (physical.2 z h)⟩
  let cv (z : Site) (hz : z∈L):=markAt p q p U V i keyIn z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  cases F with
  | empty=>exact ⟨(none,none),rfl,by simp,sup⟩
  | first z=>exact ⟨(some (cv z (sup.1 z rfl)),none),rfl,by simp,sup⟩
  | second y=>exact ⟨(none,some (cv y (sup.2 y rfl))),rfl,by simp,sup⟩
  | both z y=>
    let a:=cv z (sup.1 z rfl)
    let b:=cv y (sup.2 y rfl)
    refine ⟨(some a,some b),rfl,?_,sup⟩
    intro x ax bx
    have eq : y=z:=congrArg (fun j : carrier n p q U (key p i)=>loc j.val) ((Option.some.inj bx).trans (Option.some.inj ax).symm)
    exact valid z rfl (congrArg some eq)

/-- Empty slot and absent mark both retain their meaning under the encoding. -/
theorem paper_members {n d l} (v : Option (line n d l)×Option (line n d l)) (z : GridPoint) :
    z∈points v.1++points v.2 ↔ loc z∈frozenMarks (siteRecord v) := by
  have eq (y : GridPoint) : loc z=loc y ↔ z=y:=⟨fun h=>congrArg point h,fun h=>congrArg loc h⟩
  rcases v with ⟨a,b⟩;cases a <;> cases b <;> simp [points,siteRecord,frozenMarks,unpackRecord,eq,or_comm]

theorem feasible_marks {n d l} (v : Option (line n d l)×Option (line n d l)) (valid : ∀u,v.1=some u→v.2≠some u) :
    ∀x∈points v.1,x∉points v.2 := by
  intro x h g
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
  obtain ⟨v',hv,eq⟩:=List.mem_map.mp g
  exact valid u (Option.mem_toList.mp hu) ((Option.mem_toList.mp hv).trans (congrArg some (Subtype.ext eq)))

end
end NoFourCircle.ThirdLayer.MergedRootLines
