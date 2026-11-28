import NoFourOnACircleV3_3_HostThirdGlobalClip
import NoFourOnACircleV3_3_HostThirdReferenceMass

/-! # Total raw and clipped third mass on an actual host -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.FixedOrder ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots FirstSource FirstDirections FirstLineGraph SecondGraph
open RootTestGeometry RootTestVariance PaperScale JointPattern.Grid ThirdGraph TwoColourPopulation FractionalClipping
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem raw_total (D : Data) (S T : List ThirdLayer.Site) :
    total (D.graphBase S T) (D.graphRaw S T)=∑p∈D.sites.toFinset,D.actual S T p := by
  have image : Finset.univ.image (@coordinates D.n)=grid D.n := by
    ext x
    constructor
    · intro hx;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hx;exact square_coords_mem p
    · intro hx;obtain ⟨p,rfl⟩:=coords_cover hx;exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  have full : total (D.graphBase S T) (D.graphRaw S T)=∑p∈grid D.n,D.masked S T p := by
    rw [total,←List.sum_toFinset _ (graph_base_nodup D S T),←image,Finset.sum_image (coordinates_injective D.n).injOn]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ notin
    change D.graphRaw S T p=0
    simpa [Data.graphBase] using notin
  rw [full]
  have eq:=masked_total D S T (fun _=>True)
  simpa only [if_true,total,←List.sum_toFinset _ (grid D.n).nodup_toList,Finset.toList_toFinset,
    ←List.sum_toFinset _ (sites_nodup D)] using eq

theorem raw_mass_lower {c n host} (E : HostPopulation.Construction c n host)
    (w : LoadWindow (HostTransfer.modelData E)) (cmp : physicalComparison E) :
    let D:=HostTransfer.modelData E
    (∑p∈D.sites.toFinset,D.reference p .free)-2*(n:ℚ)^2*momentTolerance E ≤
      ∑o∈HostTransfer.atoms E,E.population.mass o*∑p∈D.sites.toFinset,D.actual (HostTransfer.first E o) (HostTransfer.second E o) p := by
  intro D
  have nn : 0≤momentTolerance E:=by unfold momentTolerance;positivity
  have sc:=prefactor_scale D w
  have ap : 0≤2*D.prefactor:=by linarith only [sc.1]
  have le (p) (hp : p∈D.sites.toFinset) : D.reference p .free-2*momentTolerance E≤
      ∑o∈HostTransfer.atoms E,E.population.mass o*D.actual (HostTransfer.first E o) (HostTransfer.second E o) p := by
    have h:=(cmp.1 p (List.mem_toFinset.mp hp)).1
    dsimp only at h
    rw [ThirdLayer.MergedRootLines.total_atoms] at h
    have old : D.model.reference p .free-momentTolerance E≤
      ∑o∈HostTransfer.atoms E,E.population.mass o*D.model.actual (HostTransfer.first E o) (HostTransfer.second E o) p := by linarith only [h]
    have mul:=mul_le_mul_of_nonneg_left old ap
    have err:=mul_le_mul_of_nonneg_right sc.2 nn
    change 2*D.prefactor*D.model.reference p .free-2*momentTolerance E≤_
    simp_rw [actual_scaled]
    rw [show (∑o∈HostTransfer.atoms E,E.population.mass o*(2*D.prefactor*D.model.actual (HostTransfer.first E o) (HostTransfer.second E o) p))=
      2*D.prefactor*(∑o∈HostTransfer.atoms E,E.population.mass o*D.model.actual (HostTransfer.first E o) (HostTransfer.second E o) p) by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro o _;ring]
    nlinarith only [mul,err]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply le_trans _ (Finset.sum_le_sum le)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have card : D.sites.toFinset.card≤n^2 := by
    have z:=Finset.card_le_card (show D.sites.toFinset⊆grid n from fun p hp=>site_grid D (List.mem_toFinset.mp hp))
    exact z.trans (grid_card n)
  have rat : (D.sites.toFinset.card:ℚ)≤(n:ℚ)^2 := by exact_mod_cast card
  nlinarith only [mul_le_mul_of_nonneg_right rat nn]

theorem clipped_total_lower {c n host} (E : HostPopulation.Construction c n host)
    (w : LoadWindow (HostTransfer.modelData E)) (cmp : physicalComparison E)
    (discount : E.population.Ω→FirstLineGraph.Site n→ℚ) (loss : ℚ)
    (small : ∑o∈HostTransfer.atoms E,E.population.mass o*total
       ((HostTransfer.modelData E).graphBase (HostTransfer.first E o) (HostTransfer.second E o))
       (fun p=>(HostTransfer.modelData E).graphRaw (HostTransfer.first E o) (HostTransfer.second E o) p-discount o p)≤loss) :
    let D:=HostTransfer.modelData E
    (∑p∈D.sites.toFinset,D.reference p .free)-2*(n:ℚ)^2*momentTolerance E-loss ≤
      ∑o∈HostTransfer.atoms E,E.population.mass o*total (D.graphBase (HostTransfer.first E o) (HostTransfer.second E o)) (discount o) := by
  intro D
  have diff (o : E.population.Ω) :
      total (D.graphBase (HostTransfer.first E o) (HostTransfer.second E o)) (fun p=>D.graphRaw (HostTransfer.first E o) (HostTransfer.second E o) p-discount o p)=
      (∑p∈D.sites.toFinset,D.actual (HostTransfer.first E o) (HostTransfer.second E o) p)-
        total (D.graphBase (HostTransfer.first E o) (HostTransfer.second E o)) (discount o) := by
    rw [←raw_total]
    unfold total
    generalize D.graphBase (HostTransfer.first E o) (HostTransfer.second E o)=ls
    induction ls with
    | nil=>simp
    | cons p ls ih=>simp only [List.map_cons,List.sum_cons,ih];ring
  have raw:=raw_mass_lower E w cmp
  have price : (∑o∈HostTransfer.atoms E,E.population.mass o*∑p∈D.sites.toFinset,D.actual (HostTransfer.first E o) (HostTransfer.second E o) p)-
      (∑o∈HostTransfer.atoms E,E.population.mass o*total (D.graphBase (HostTransfer.first E o) (HostTransfer.second E o)) (discount o))≤loss := by
    rw [←Finset.sum_sub_distrib]
    apply le_trans _ small
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro o _
    rw [←mul_sub,diff]
  linarith only [raw,price]

theorem reference_mass_sites (D : Data) (w : LoadWindow D) :
    D.prefactor*D.density-20/D.H-32*D.H/D.n≤(∑p∈D.sites.toFinset,D.reference p .free)/(D.n:ℚ)^2 := by
  have h:=reference_mass D w.window w.positive w.density w.width w.first w.second w.trial
  have image : D.sites.toFinset=(HostAxisMass.allowed D.n D.host).toFinset.image loc := by
    ext z;simp [Data.sites]
  rw [image,Finset.sum_image]
  · exact h
  · intro x _ y _ eq
    exact congrArg point eq

end
end NoFourCircle.HostThird
