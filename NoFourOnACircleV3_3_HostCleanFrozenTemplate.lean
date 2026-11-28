import NoFourOnACircleV3_3_HostCleanPartnerTemplate
import NoFourOnACircleV3_2_CleanFrozenTemplate

/-! # A frozen host record inherits the exact ambient geometric separation -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy HostFrozenLine PopulationTransfer
open PaperScale HostFrozenLine.Local MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable

def frozenTemplate {r n host p q U V} (k : @Slots r p q U V)
    (v : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val)) : Table n host p q U V :=
  Function.update (fun _=>(none,none)) k v

theorem ambient_frozen {r n host p q U V} (k : @Slots r p q U V)
    (v : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val)) :
    ambientTable (frozenTemplate k v)=MergedRootLines.frozenTemplate k
      (v.1.map Geometry.point,v.2.map Geometry.point) := by
  funext j
  by_cases h:j=k
  · subst j;simp only [ambientTable,frozenTemplate,MergedRootLines.frozenTemplate,Function.update_self]
  · simp [ambientTable,frozenTemplate,MergedRootLines.frozenTemplate,h]

theorem clean_frozen_template {r n host p q U V} (k : @Slots r p q U V) (pk : key p k.val.1=k.val)
    (pq : aligned (direction r k.val.1) p q=true) (v : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val))
    (dis : ∀x∈points v.1,x∉points v.2)
    (free : ∀x∈points v.1++points v.2,p≠loc x ∧ q≠loc x) :
    CleanDemands (demands n host p q U V (frozenTemplate k v)) := by
  apply of_ambient_clean
  rw [ambient_demands,ambient_frozen]
  have a : FrozenLine.points (v.1.map Geometry.point)=points v.1 := by cases v.1 <;> rfl
  have b : FrozenLine.points (v.2.map Geometry.point)=points v.2 := by cases v.2 <;> rfl
  apply MergedRootLines.clean_frozen_template k pk pq
  · simpa only [a,b] using dis
  · simpa only [a,b] using free

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
