import NoFourOnACircleV3_2_MergedRootLines
import NoFourOnACircleV3_2_PhysicalLeading
import NoFourOnACircleV3_2_AxisVacancy

namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The single table of physical entries for a pair of roots and any
two sub-inventories of requested directions. -/
def physicalTable {c n} (E : Construction c n) (p q : Site) (U V : Finset (Index (R n))) (j : E.population.Ω)
    (k : Slots p q U V) : Option (carrier n p q U k.val)×Option (carrier n p q U k.val) :=
  FrozenLine.observed E (point (direction (R n) k.val.1)) (point (pivot p q U k.val)) j

def siteRecord {L : Finset GridPoint} (entry : Option L×Option L) : LineRecords.Record Site :=
  match entry.1,entry.2 with
  | none,none => .empty
  | some x,none => .first (loc x.val)
  | none,some y => .second (loc y.val)
  | some x,some y => .both (loc x.val) (loc y.val)

private theorem recover {n} (d p : Site) (L : List GridPoint) (board : ∀x∈L,x∈squarePoints n)
    (v : Option (line n (point d) (point p)))
    (hit : ∀u : line n (point d) (point p),v=some u ↔ u.val∈L) :
    (L.map loc).find? (aligned d p)=v.map (fun u=>loc u.val) := by
  cases s : (L.map loc).find? (aligned d p) with
  | none =>
    cases h : v with
    | none => rfl
    | some y =>
      have inside:=(hit y).mp h
      have alignedY:=of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp y.prop)).2
      have miss:=List.find?_eq_none.mp s (loc y.val) (List.mem_map_of_mem (f:=loc) inside)
      exact (miss (decide_eq_true alignedY)).elim
  | some x =>
    obtain ⟨z,hz,eq⟩:=List.mem_map.mp (List.mem_of_find?_eq_some s)
    have align:=List.find?_some s
    have zo : aligned d p (loc z)=true:=eq.symm ▸align
    have inside : z∈line n (point d) (point p):=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨board z hz,zo⟩)
    have picked: v=some ⟨z,inside⟩:=(hit _).mpr hz
    rw [picked];exact congrArg some eq.symm

/-- At every actual sample atom the unique dependent table decodes to
the original ThirdLayer.actualRecord at either of its two roots. -/
theorem observed_table_record {c n} (E : Construction c n) (p q x : Site) (U V : Finset (Index (R n))) (i : Index (R n))
    (h : key x i∈merged p q U V) (j : E.population.Ω) :
    siteRecord (physicalTable E p q U V j ⟨key x i,h⟩)=
      actualRecord (direction (R n) i) x ((asExperiment E).first j) ((asExperiment E).second j) := by
  let d:=direction (R n) i
  let t:=pivot p q U (key x i)
  let entry:=FrozenLine.observed E (point d) (point t) j
  have hd : point d∈dirs (R n):=List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
  have legal:=joint_support E.window E.positive E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support j
  have old:=recover d t (E.population.outcome j).1
    (fun z hz=>List.mem_toFinset.mp (legal.2.1.1 (List.mem_toFinset.mpr hz))) entry.1
    (fun u=>(FrozenLine.observed_hits E _ _ hd j u).1)
  have new:=recover d t (E.population.outcome j).2
    (fun z hz=>List.mem_toFinset.mp (legal.2.2.1.1 (List.mem_toFinset.mpr hz))) entry.2
    (fun u=>(FrozenLine.observed_hits E _ _ hd j u).2)
  rw [←actual_canonical p q x U V i h]
  change siteRecord entry=actualRecord d t ((E.population.outcome j).1.map loc) ((E.population.outcome j).2.map loc)
  unfold actualRecord;rw [old,new]
  cases h : entry.1 <;> cases h' : entry.2 <;> simp [siteRecord,h,h']

theorem reflecting_alignment {n r} (i : Index r) (z : ℤ) (a : Chord)
    (pair : a∈reflectedPairs (grid n) (heavyB r) (PaperPattern.Rejection.Pools.axis (point (direction r i)) z)) :
    a.1≠a.2 ∧ aligned (direction r i) a.1 a.2=true := by
  have info:=(mem_pairs ..).mp pair
  exact ⟨info.2.2.1,decide_eq_true (SecondGeometry.normal_align (p:=point a.1) (u:=point a.2) info.2.2.2.2)⟩

/-- Concrete common-axis root pairs produce two separate compulsory
keys. This uses only membership in the physical reflected-pair set and
the original cross-root omission. -/
theorem axis_forced_lines {n r} (i : Index r) (z : ℤ) (a b : Chord)
    (ea : a∈reflectedPairs (grid n) (heavyB r) (PaperPattern.Rejection.Pools.axis (point (direction r i)) z))
    (eb : b∈reflectedPairs (grid n) (heavyB r) (PaperPattern.Rejection.Pools.axis (point (direction r i)) z))
    (ok : ¬Exceptional (inventory r).toFinset a b) (U V : Finset (Index r)) (iu : i∈U) (iv : i∈V) :
    Disjoint (face a.1 U) (face b.1 V) ∧ key a.1 i≠key b.1 i ∧
    (∀j,aligned (direction r j) a.1 a.2=true ↔ j=i) ∧
    (∀j,aligned (direction r j) b.1 b.2=true ↔ j=i) ∧
    (∀j,¬aligned (direction r j) a.1 b.2=true) ∧ (∀j,¬aligned (direction r j) b.1 a.2=true) := by
  obtain ⟨neA,first⟩:=reflecting_alignment i z a ea
  obtain ⟨neB,second⟩:=reflecting_alignment i z b eb
  have dis:=axis_disjoint ok U V
  exact ⟨dis,fun eq=>Finset.disjoint_left.mp dis (Finset.mem_image_of_mem (key a.1) iu)
    (eq.symm ▸Finset.mem_image_of_mem (key b.1) iv),forced_partners ok neA neB i first second⟩

end
end NoFourCircle.ThirdLayer.MergedRootLines
