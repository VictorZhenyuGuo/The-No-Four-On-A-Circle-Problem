import NoFourOnACircleV3_3_HostGeometryEmbedding

/-! # Host clean demands reuse the ambient deterministic witness families -/
namespace NoFourCircle.HostFrozenLine.Local
open RootTestGeometry RootTestVariance FirstSource TwoColourPopulation PaperScale
open HostRegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Family := FrozenLine.Local.Family
abbrev supp {ι : Type*} {n host} (r : ι→Demand n host) (i : ι) := line n host (r i).d (r i).p
abbrev transverse {ι : Type*} {n host} (r : ι→Demand n host) (i j : ι) :=
  FrozenLine.Local.transverse (Geometry.family r) i j

structure CleanDemands {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) : Prop where
  distinctLines : ∀i j,i≠j→transverse r i j ∨ ¬parallel (r i).d (r i).p (r j).p
  freeIntersections : ∀i j,i≠j→∀x∈supp r i,x∈supp r j→loc x∉desired r
  positiveMarks : ¬obstruction r (prescribedEntry r)

abbrev Clean {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) := FrozenLine.Local.Clean (Geometry.family r) nz

/-- Any frozen point belongs to the host.  Thus an ambient line crossing
outside the host cannot violate the free-crossing condition. -/
theorem ambient_clean {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host)
    (C : CleanDemands r) : FrozenLine.Local.CleanDemands (Geometry.family r) := by
  refine ⟨C.distinctLines,?_,?_⟩
  · intro i j ij x ix jx pin
    have h : x∈host := Geometry.desired_inside r (by simpa using pin)
    have inside (k) (hx : x∈FrozenLine.line n (r k).d (r k).p) : x∈supp r k := by
      have raw := List.mem_filter.mp (List.mem_toFinset.mp hx)
      exact List.mem_toFinset.mpr ((HostKernel.mem_line ..).mpr ⟨raw.1,of_decide_eq_true raw.2,h⟩)
    exact C.freeIntersections i j ij x (inside i ix) (inside j jx) (by simpa using pin)
  · simpa only [Geometry.prescribed_entries,Geometry.obstruction_entries] using C.positiveMarks

theorem from_demands {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) (C : CleanDemands r) : Clean r nz :=
  FrozenLine.Local.from_demands (Geometry.family r) nz (ambient_clean r C)

theorem demand_size {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host)
    (rp : 1≤R n) (C : CleanDemands r) : (desired r).card=prescribed r := by
  simpa only [Geometry.desired_family,Geometry.prescribed_family] using
    FrozenLine.Local.demand_size (Geometry.family r) rp (ambient_clean r C)

theorem diagonal_clean {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (C : CleanDemands r) :
    ∀i p,(r i).first=some p→(r i).second≠some p := by
  intro i p f g
  apply C.positiveMarks
  left
  refine ⟨i,p.val,?_,?_⟩ <;> simp [prescribedEntry,points,f,g]

private def retarget {n : ℕ} {T U : Finset ThirdLayer.Site} (eq : T=U) (F : Family n T) : Family n U where
  grade := F.grade
  low := F.low
  high := F.high
  witnesses := F.witnesses
  proper := by rw [←eq]; exact F.proper
  bound := F.bound

/-- Full-board witness families are valid supersets for the restricted host;
the count and actual marked witnesses retain their original coordinates. -/
def cases {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) : List (Family n (desired r)) :=
  (FrozenLine.Local.cases (Geometry.family r) nz).map (retarget (Geometry.desired_family r))

theorem cases_count {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) :
    let m:=Fintype.card ι;let t:=(desired r).card;let d:=(SecondGeometry.directions (R n)).card
    (cases r nz).length≤m^2+m*(t*d)+m^2*d+m^2*(16*(1+t)^4) := by
  simpa only [cases,List.length_map,Geometry.desired_family] using
    FrozenLine.Local.cases_count (Geometry.family r) nz

theorem classified {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host)
    (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0) (clean : Clean r nz) (rp : 1≤R n)
    (u : ∀k,Entry (r k)) (pos : coefficient r u≠0) (irr : ¬regular r u) :
    (∃i,u∈meet r i i false true) ∨ ∃g∈cases r nz,∃w∈g.witnesses,w⊆needed r u := by
  have positive : FrozenLine.coefficient (Geometry.family r) (Geometry.entries u)≠0 := by simpa using pos
  have obstruction' : FrozenLine.obstruction (Geometry.family r) (Geometry.entries u) :=
    (Geometry.obstruction_entries r u).mpr (irregular_witness r u rp irr)
  rcases FrozenLine.Local.classified_from_obstruction (Geometry.family r) nz clean
      (Geometry.entries u) positive obstruction' with ⟨i,hi⟩|⟨g,hg,w,hw,sub⟩
  · left
    obtain ⟨_,_,_,x,hx,hy⟩ := Finset.mem_filter.mp hi
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos,irr,x,?_,?_⟩⟩
    · simpa only [Geometry.entries,Geometry.marks_entry] using hx
    · simpa only [Geometry.entries,Geometry.marks_entry] using hy
  · right
    refine ⟨retarget (Geometry.desired_family r) g,List.mem_map.mpr ⟨g,hg,rfl⟩,w,hw,?_⟩
    simpa only [Geometry.needed_entries] using sub

end
end NoFourCircle.HostFrozenLine.Local
