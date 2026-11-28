import NoFourOnACircleV3_3_HostMergedRootLines
import NoFourOnACircleV3_3_HostPhysicalSupport

/-! # The actual merged host record at both roots -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable

def physicalTable {c n host} (E : HostPopulation.Construction c n host) (p q : Site)
    (U V : Finset (Index (R n))) (j : E.population.Ω) : Table n host p q U V :=
  fun k=>HostFrozenLine.observed E (point (direction (R n) k.val.1)) (point (pivot p q U k.val)) j

private theorem recover {n host} (d p : Site) (L : List GridPoint) (board : ∀x∈L,x∈squarePoints n) (allowed : ∀x∈L,x∈host)
    (v : Option (line n host (point d) (point p)))
    (hit : ∀u : line n host (point d) (point p),v=some u ↔ u.val∈L) :
    (L.map loc).find? (aligned d p)=v.map (fun u=>loc u.val) := by
  cases s : (L.map loc).find? (aligned d p) with
  | none =>
    cases h : v with
    | none => rfl
    | some y =>
      have inside:=(hit y).mp h
      have alignedY:=((HostKernel.mem_line ..).mp (List.mem_toFinset.mp y.prop)).2.1
      have miss:=List.find?_eq_none.mp s (loc y.val) (List.mem_map_of_mem (f:=loc) inside)
      exact (miss (decide_eq_true alignedY)).elim
  | some x =>
    obtain ⟨z,hz,eq⟩:=List.mem_map.mp (List.mem_of_find?_eq_some s)
    have align:=List.find?_some s
    have zo : aligned d p (loc z)=true:=eq.symm ▸align
    have inside : z∈line n host (point d) (point p):=
      List.mem_toFinset.mpr ((HostKernel.mem_line ..).mpr ⟨board z hz,of_decide_eq_true zo,allowed z hz⟩)
    have picked: v=some ⟨z,inside⟩:=(hit _).mpr hz
    rw [picked];exact congrArg some eq.symm

/-- At every actual sample atom the unique dependent table decodes to
the original ThirdLayer.actualRecord at either of its two roots. -/
theorem observed_table_record {c n host} (E : HostPopulation.Construction c n host) (p q x : Site) (U V : Finset (Index (R n))) (i : Index (R n))
    (h : key x i∈merged p q U V) (j : E.population.Ω) :
    siteRecord (physicalTable E p q U V j ⟨key x i,h⟩)=
      actualRecord (direction (R n) i) x (HostTransfer.first E j) (HostTransfer.second E j) := by
  let d:=direction (R n) i
  let t:=pivot p q U (key x i)
  let entry:=HostFrozenLine.observed E (point d) (point t) j
  have hd : point d∈dirs (R n):=List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
  have oldHost (z) (hz:z∈(E.population.outcome j).1) :=
    (HostThird.mem_sites (HostTransfer.modelData E) (loc z)).mp
      (HostTransfer.first_in_host E j _ (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have newHost (z) (hz:z∈(E.population.outcome j).2) :=
    (HostThird.mem_sites (HostTransfer.modelData E) (loc z)).mp
      (HostTransfer.second_in_host E j _ (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have old := recover d t (E.population.outcome j).1 (fun z hz=>(oldHost z hz).1)
    (fun z hz=>(oldHost z hz).2) entry.1 (fun u=>(HostFrozenLine.observed_hits E _ _ hd j u).1)
  have new := recover d t (E.population.outcome j).2 (fun z hz=>(newHost z hz).1)
    (fun z hz=>(newHost z hz).2) entry.2 (fun u=>(HostFrozenLine.observed_hits E _ _ hd j u).2)
  rw [←actual_canonical p q x U V i h]
  change siteRecord entry=actualRecord d t ((E.population.outcome j).1.map loc) ((E.population.outcome j).2.map loc)
  unfold actualRecord;rw [old,new]
  cases h : entry.1 <;> cases h' : entry.2 <;> simp [siteRecord,h,h']


end
end NoFourCircle.ThirdLayer.HostMergedRootLines
