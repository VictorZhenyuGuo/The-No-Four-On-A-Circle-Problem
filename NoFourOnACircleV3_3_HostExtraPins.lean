import NoFourOnACircleV3_3_HostFixedReference
namespace NoFourCircle.HostFrozenLine
open FirstSource
noncomputable section
attribute [local instance] Classical.propDecidable

def pinAt (L : Finset GridPoint) (z : GridPoint) : Option L := if h : z∈L then some ⟨z,h⟩ else none

def unpaid {α : Type*} (r f : Option α) := if r.isSome then none else f

end
end NoFourCircle.HostFrozenLine
