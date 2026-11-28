import NoFourOnACircleV3_2_ThirdPublicResources
import NoFourOnACircleV3_2_ThirdIncidence
import NoFourOnACircleV3_2_AllReflectionAxes

/-! # History-independent representatives of physical line and bisector addresses -/
namespace NoFourCircle.ThirdGraph
open FirstLineGraph FirstDirections SecondGraph FirstSource PaperScale ThirdLayer TwoColourPopulation
open ThirdLayer.MergedRootLines ThirdLayer.SquareReference ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

def lineSitesFor {n r} (i : Dir r) (s : ℤ) (p : FirstLineGraph.Site n) := FirstLineGraph.intercept (direction r i) p=s

def axisSitesFor {n r} (i : Dir r) (s : ℤ) (p u : FirstLineGraph.Site n) :=
  u≠p ∧ FirstLineGraph.intercept (direction r i) p=FirstLineGraph.intercept (direction r i) u ∧ polar (direction r i) p u=s

theorem line_witness {n r} (old : Bool→Finset (FirstLineGraph.Site n)) (i : Dir r) (s : ℤ)
    (mem : Resource.line i s∈pool old) : ∃p : FirstLineGraph.Site n,lineSitesFor i s p:=by
  obtain ⟨⟨x,p⟩,_,hit⟩:=Finset.mem_image.mp mem
  exact ⟨p,(touches_line old p i s).mp ⟨x,hit⟩⟩

theorem axis_witness {n r} (old : Bool→Finset (FirstLineGraph.Site n)) (i : Dir r) (s : ℤ)
    (mem : Resource.axis i s∈pool old) : ∃p u : FirstLineGraph.Site n,axisSitesFor i s p u:=by
  obtain ⟨⟨x,p⟩,_,hit⟩:=Finset.mem_image.mp mem
  obtain ⟨t,u,h,eq⟩:=(touches_axis old p i s).mp ⟨x,hit⟩
  have a:=partner_spec h
  exact ⟨p,u,a.2.1,a.2.2.symm,eq⟩

theorem axis_from_sites {n} (i : Dir (R n)) (s : ℤ) (p u : FirstLineGraph.Site n)
    (mem : axisSitesFor i s p u) : ProbeGraph.axisOf (coordinates p) (coordinates u)=axisOfLabel i s:=by
  have al : aligned (direction (R n) i) (coordinates p) (coordinates u)=true:=by
    apply decide_eq_true;obtain ⟨_,eq,_⟩:=mem;unfold FirstLineGraph.intercept at eq;linarith only [eq]
  rw [lattice_axis_eq i (coordinates p) (coordinates u) (fun h=>mem.1 (coordinates_injective n h)) al]
  exact congrArg (fun k=>axisOfLabel i k) mem.2.2

theorem count_cubic {n r} (hn : 1≤n) (hr : 1≤r) :
    2*(inventory r).length*(8*r*n+1)≤1800*n*r^3:=by
  have len : (inventory r).length≤100*r^2:=by simpa [inventory] using heavy_rank r hr
  have rn : 1≤r*n:=Nat.mul_pos hr hn
  calc
    _≤2*(100*r^2)*(9*r*n):=Nat.mul_le_mul (Nat.mul_le_mul_left _ len) (by nlinarith only [rn])
    _=1800*n*r^3:=by ring

end
end NoFourCircle.ThirdGraph
