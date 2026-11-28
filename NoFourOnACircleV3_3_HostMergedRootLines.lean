import NoFourOnACircleV3_3_HostCrossingRecords
import NoFourOnACircleV3_2_PhysicalMergedTable

/-! # One actual host carrier per merged geometric line -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer
open HostFrozenLine
noncomputable section
attribute [local instance] Classical.propDecidable

export MergedRootLines (Index Key intercept key intercept_iff along_unique face merged member
  line_overlap regular_endpoints axis_disjoint forced_partners pivot canonical_key Slots
  actual_canonical siteRecord reflecting_alignment axis_forced_lines)

def carrier {r} (n : ℕ) (host : Finset GridPoint) (p q : Site) (U : Finset (Index r)) (k : Key r) :=
  HostFrozenLine.line n host (point (direction r k.1)) (point (pivot p q U k))

abbrev Table {r} (n : ℕ) (host : Finset GridPoint) (p q : Site) (U V : Finset (Index r)) :=
  (k : Slots p q U V)→Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val)

def demands {r} (n : ℕ) (host : Finset GridPoint) (p q : Site) (U V : Finset (Index r))
    (pick : Table n host p q U V) (k : Slots p q U V) : HostFrozenLine.Demand n host :=
  ⟨point (direction r k.val.1),point (pivot p q U k.val),(pick k).1,(pick k).2⟩

theorem demands_heavy {r} (n : ℕ) (host : Finset GridPoint) (p q : Site) (U V : Finset (Index r))
    (pick : Table n host p q U V) (k : Slots p q U V) : (demands n host p q U V pick k).d∈dirs r :=
  List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
