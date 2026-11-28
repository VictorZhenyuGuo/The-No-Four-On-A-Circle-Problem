import NoFourOnACircleV3_3_HostFixedMarkVacancies
import NoFourOnACircleV3_2_FreeQueryAxes
namespace NoFourCircle.HostProbe
open TwoColourPopulation MomentVacancy ThirdLayer.PopulationTransfer FirstDirections FirstSource PaperScale
open ThirdLayer ThirdLayer.LocalProbeLoss ThirdLayer.TwoAxisRoots ThirdLayer.AxisVacancy RootTestGeometry JointPattern.Grid JointPattern.Codegree SecondGeometry
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A query occupied by any prescribed opposite-label pair annihilates
the complete product, even when there are other random query axes. -/
theorem forced_family_zero {c n host} (E : HostPopulation.Construction c n host) (I Q : List Site) (A : Finset Axis)
    (forced : ¬freeAxes n (R n) I Q A.toList) : vacancyMass E I Q A=0 := by
  unfold freeAxes at forced
  push_neg at forced
  obtain ⟨p,hp,u,hu,chord,axis⟩:=forced
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hp)
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨_,d,hd,par⟩:=chord
  by_cases ne : z=v
  · subst v
    apply Finset.sum_eq_zero
    intro j hj
    have apart : ¬ (z∈HostTransfer.first E j ∧ z∈HostTransfer.second E j) := by
      rintro ⟨hx,hy⟩
      have mem {L : List GridPoint} {v : Site} (h : v∈L.map loc) : point v∈L.toFinset := by
        obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h;exact List.mem_toFinset.mpr hp
      exact Finset.disjoint_left.mp (HostTransfer.support E j).1.1 (mem hx) (mem hy)
    have no : ¬(I.toFinset⊆(HostTransfer.first E j).toFinset ∧ Q.toFinset⊆(HostTransfer.second E j).toFinset) := fun h=>
      apart ⟨List.mem_toFinset.mp (h.1 (List.mem_toFinset.mpr hz)),List.mem_toFinset.mp (h.2 (List.mem_toFinset.mpr hv))⟩
    change (E.population.mass j*markMask E I Q j)*_=0
    rw [HostProbe.markMask,if_neg no,mul_zero,zero_mul]
  have hb : heavyB (R n) z v=true := by
    apply List.any_eq_true.mpr
    refine ⟨d,List.mem_toFinset.mp hd,decide_eq_true ?_⟩
    unfold parallel at par ⊢
    linarith only [par]
  have ha : ProbeGraph.axisOf z v∈A:=by rw [ProbeGraph.axis_symmetric z v];exact Finset.mem_toList.mp axis
  apply Finset.sum_eq_zero
  intro j _
  change (E.population.mass j*markMask E I Q j)*(∏a∈A,vacancy (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j) a)=0
  by_cases mark : I.toFinset⊆(HostTransfer.first E j).toFinset ∧ Q.toFinset⊆(HostTransfer.second E j).toFinset
  · have yes := (occupied_iff_chord (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j) (ProbeGraph.axisOf z v)).mpr
      ⟨z,List.mem_toFinset.mp (mark.1 (List.mem_toFinset.mpr hz)),v,List.mem_toFinset.mp (mark.2 (List.mem_toFinset.mpr hv)),ne,hb,rfl⟩
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero ha (show ThirdLayer.vacancy _ _ _ _=0 from if_pos yes))
  · rw [HostProbe.markMask,if_neg mark,mul_zero,zero_mul]

end
end NoFourCircle.HostProbe
