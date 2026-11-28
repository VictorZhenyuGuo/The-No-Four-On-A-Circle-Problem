import NoFourOnACircleV3_2_ThirdPhysical
import NoFourOnACircleV3_2_TotalRawMean
namespace NoFourCircle.ThirdGraph
open FirstLineGraph ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.SquareReference
open ThirdLayer.PopulationTransfer ThirdLayer.MergedRootLines TwoColourPopulation FirstSource
open FractionalClipping
noncomputable section
attribute [local instance] Classical.propDecidable

theorem raw_total {c n} (E : Construction c n) (S T : List ThirdLayer.Site) :
    total (activeBase E S T) (squareRaw E S T)=∑p∈grid n,(model E).actual S T p := by
  have image : Finset.univ.image (@coordinates n)=grid n:=by
    ext x;constructor
    · intro hx;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hx;exact square_coords_mem p
    · intro hx;obtain ⟨p,rfl⟩:=coords_cover hx;exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  rw [total,←List.sum_toFinset _ (active_nodup E S T),←image,Finset.sum_image (coordinates_injective n).injOn]
  apply Finset.sum_subset (Finset.subset_univ _);intro p _ notin
  change squareRaw E S T p=0;simpa [activeBase] using notin

theorem clipped_total_lower {c n} (E : Construction c n) (cmp : physicalComparison E)
    (discount : E.population.Ω→FirstLineGraph.Site n→ℚ) (loss : ℚ)
    (small : let X:=asExperiment E
       ∑o∈X.atoms,X.law.mass o*total (activeBase E (X.first o) (X.second o))
          (fun p=>squareRaw E (X.first o) (X.second o) p-discount o p)≤loss) :
    let X:=asExperiment E
    (∑p∈grid n,(model E).reference p .free)-(n:ℚ)^2*tolerance E-loss ≤
       ∑o∈X.atoms,X.law.mass o*total (activeBase E (X.first o) (X.second o)) (discount o) := by
  intro X
  have diff (o : X.law.Ω) :
      total (activeBase E (X.first o) (X.second o)) (fun p=>squareRaw E (X.first o) (X.second o) p-discount o p)=
      (∑p∈grid n,(model E).actual (X.first o) (X.second o) p)-total (activeBase E (X.first o) (X.second o)) (discount o) := by
    rw [←raw_total]
    unfold total
    generalize activeBase E (X.first o) (X.second o)=ls
    induction ls with
    | nil=>simp
    | cons p ls ih=>simp only [List.map_cons,List.sum_cons,ih];ring
  have raw:=raw_mass_lower E cmp
  have price : (∑o∈X.atoms,X.law.mass o*∑p∈grid n,(model E).actual (X.first o) (X.second o) p)-
      (∑o∈X.atoms,X.law.mass o*total (activeBase E (X.first o) (X.second o)) (discount o))≤loss := by
    rw [←Finset.sum_sub_distrib];apply le_trans _ small
    apply le_of_eq;apply Finset.sum_congr rfl;intro o _
    rw [←mul_sub, diff]
  linarith only [raw,price]

end
end NoFourCircle.ThirdGraph
