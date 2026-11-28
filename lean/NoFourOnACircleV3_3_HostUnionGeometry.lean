import NoFourOnACircleV3_3_HostThirdSupport
import NoFourOnACircleV3_2_UnionGeometry
namespace NoFourCircle.HostDeletion
open ThirdLayer ThirdLayer.SquareReference ThirdLayer.PopulationTransfer ThirdLayer.TwoAxisRoots
open ThirdGraph TwoColourPopulation PaperScale FirstDirections FirstSource
noncomputable section
set_option maxHeartbeats 700000
attribute [local instance] Classical.propDecidable

variable {c : ℝ} {n : ℕ} {host : Finset GridPoint} (E : HostPopulation.Construction c n host)
  (w : HostThird.LoadWindow (HostTransfer.modelData E))
  (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n)

abbrev actualUnion := HostThird.unionLaw E (HostThird.actualLast E w degrees)

theorem union_board (o : (actualUnion E w degrees).Ω) : (actualUnion E w degrees).outcome o⊆grid n :=
  fun _ hp=>HostThird.site_grid _ (HostThird.actual_union_host E w degrees o _ hp)

theorem union_host (o : (actualUnion E w degrees).Ω) :
    ∀p∈(actualUnion E w degrees).outcome o,point p∈host :=
  fun _ hp=>((HostThird.mem_sites _ _).mp (HostThird.actual_union_host E w degrees o _ hp)).2

theorem union_heavy_line (o : (actualUnion E w degrees).Ω) (d p : ThirdLayer.Site)
    (hd : d∈FirstDirections.heavy (R n)) :
    (((actualUnion E w degrees).outcome o).filter (fun u=>aligned d p u)).card≤3 :=
  HostThird.support_line (HostThird.actual_support E w degrees o.1 o.2) d p (Finset.mem_toList.mpr hd)

theorem union_heavy_axis (o : (actualUnion E w degrees).Ω) (x y z t : ThirdLayer.Site)
    (ux : x∈(actualUnion E w degrees).outcome o) (uy : y∈(actualUnion E w degrees).outcome o)
    (uz : z∈(actualUnion E w degrees).outcome o) (ut : t∈(actualUnion E w degrees).outcome o)
    (nx : x≠y) (nz : z≠t) (hx : (HostTransfer.modelData E).model.heavy x y=true)
    (hz : (HostTransfer.modelData E).model.heavy z t=true)
    (eq : ProbeGraph.axisOf x y=ProbeGraph.axisOf z t) : (x=z ∧ y=t) ∨ (x=t ∧ y=z) :=
  HostThird.support_axis (HostThird.actual_support E w degrees o.1 o.2) x y z t ux uy uz ut nx nz hx hz eq

end
end NoFourCircle.HostDeletion
