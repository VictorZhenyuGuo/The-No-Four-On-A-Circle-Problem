import NoFourOnACircleV3_3_HostCrossingRecords
import NoFourOnACircleV3_2_CleanDemands

/-! # Forgetting host membership preserves every marked geometric record

Only the supporting-line subtype is enlarged.  Every selected point,
signed coefficient and required witness is unchanged. -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry RootTestVariance FirstSource TwoColourPopulation PaperScale
open HostRegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

def prescribedEntry {ι : Type*} {n host} (r : ι→Demand n host) (i : ι) : Entry (r i) :=
  ⟨(r i).first,(r i).second⟩

namespace Geometry

def point {n host d p} (x : line n host d p) : FrozenLine.line n d p :=
  ⟨x.val,List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨((HostKernel.mem_line ..).mp (List.mem_toFinset.mp x.property)).1,
      decide_eq_true ((HostKernel.mem_line ..).mp (List.mem_toFinset.mp x.property)).2.1⟩)⟩

theorem point_injective {n host d p} : Function.Injective (@point n host d p) := by
  intro x y eq
  exact Subtype.ext (congrArg (fun z : FrozenLine.line n d p=>z.val) eq)

def demand {n host} (r : Demand n host) : FrozenLine.Demand n :=
  ⟨r.d,r.p,r.first.map point,r.second.map point⟩

def entry {n host} {r : Demand n host} (u : Entry r) : FrozenLine.Entry (demand r) :=
  ⟨u.1.map point,u.2.map point⟩

def family {ι : Type*} {n host} (r : ι→Demand n host) := fun i=>demand (r i)
def entries {ι : Type*} {n host} {r : ι→Demand n host} (u : ∀i,Entry (r i)) : ∀i,FrozenLine.Entry (family r i) := fun i=>entry (u i)

@[simp] theorem points_map {n host d p} (u : Option (line n host d p)) :
    FrozenLine.points (u.map point)=points u := by
  cases u <;> rfl

@[simp] theorem members_entry {n host} {r : Demand n host} (u : Entry r) :
    FrozenLine.members (entry u)=members u := by
  simp [entry,FrozenLine.members,members]

@[simp] theorem marks_entry {n host} {r : Demand n host} (tag : Bool) (u : Entry r) :
    FrozenLine.markedSites tag (entry u)=markedSites tag u := by
  cases tag <;> simp [FrozenLine.markedSites,markedSites,entry]

@[simp] theorem sign_map {n host d p} (u v : Option (line n host d p)) :
    FrozenLine.sign (u.map point) (v.map point)=sign u v := by
  cases u <;> cases v <;> simp [FrozenLine.sign,sign,point_injective.eq_iff]

@[simp] theorem coefficient_entries {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host)
    (u : ∀i,Entry (r i)) : FrozenLine.coefficient (family r) (entries u)=coefficient r u := by
  simp [FrozenLine.coefficient,coefficient,FrozenLine.coeff,coeff,entries,entry,family,demand]

@[simp] theorem needed_entries {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host)
    (u : ∀i,Entry (r i)) : FrozenLine.needed (family r) (entries u)=needed r u := by
  ext x
  simp only [FrozenLine.needed_iff,needed_iff,entries,members_entry]

@[simp] theorem prescribed_entries {ι : Type*} {n host} (r : ι→Demand n host) :
    FrozenLine.prescribedEntry (family r)=entries (prescribedEntry r) := rfl

@[simp] theorem desired_family {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) :
    FrozenLine.desired (family r)=desired r := by
  change FrozenLine.needed (family r) (entries (prescribedEntry r))=desired r
  rw [needed_entries]
  rfl

@[simp] theorem size_map {n host d p} (u v : Option (line n host d p)) :
    FrozenLine.size (u.map point) (v.map point)=size u v := by
  cases u <;> cases v <;> rfl

@[simp] theorem prescribed_family {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) :
    FrozenLine.prescribed (family r)=prescribed r := by
  simp [FrozenLine.prescribed,prescribed,family,demand]

@[simp] theorem obstruction_entries {ι : Type*} {n host} (r : ι→Demand n host)
    (u : ∀i,Entry (r i)) : FrozenLine.obstruction (family r) (entries u) ↔ obstruction r u := by
  simp [FrozenLine.obstruction,obstruction,entries,entry,FrozenLine.members,members]

theorem desired_inside {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) {x : GridPoint}
    (hx : loc x∈desired r) : x∈host := by
  obtain ⟨i,p,hp,eq⟩ := (needed_iff r (prescribedEntry r) _).mp hx
  have eq' : p=x := congrArg FirstSource.point eq
  subst p
  rcases List.mem_append.mp hp with h|h
  all_goals
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact ((HostKernel.mem_line ..).mp (List.mem_toFinset.mp z.property)).2.2

end Geometry
end
end NoFourCircle.HostFrozenLine
