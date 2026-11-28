import NoFourOnACircleV3_2_DeletionCounts

/-! # The exceptional family of the lattice cyclic-quadrilateral counting theorem -/
namespace NoFourCircle.SquareDeletion
open ThirdLayer ThirdLayer.TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

def onCircle (Z : Finset Site) : Prop :=
  ∃p q r s : GridPoint,Concyclic p q r s ∧ fourSites p q r s=Z

def hasBases (n : ℕ) (Z : Finset Site) : Prop:=
  ∃x,shapeKey x=Z ∧ ∃a b : ℤ,Int.gcd a b=1 ∧ LightTrapezoid.Trapezoid n a b x.1 x.2

/-- Unordered sets of four distinct sites in the square on a genuine circle that
have no pair of parallel sides sharing a perpendicular bisector. -/
def asymmetric (n : ℕ) := (boardFours n).filter (fun z=>onCircle z ∧ ¬hasBases n z)

end
end NoFourCircle.SquareDeletion
