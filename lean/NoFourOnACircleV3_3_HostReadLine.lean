import NoFourOnACircleV3_3_HostPhysicalMergedTable
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
noncomputable section
attribute [local instance] Classical.propDecidable

def readLine {r n host p q U V} (F : @Table r n host p q U V) (x : Site) (i : Index r) : LineRecords.Record Site :=
  if h : key x i∈merged p q U V then siteRecord (F ⟨key x i,h⟩) else .empty

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
