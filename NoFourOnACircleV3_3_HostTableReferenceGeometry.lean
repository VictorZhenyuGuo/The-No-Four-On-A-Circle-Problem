import NoFourOnACircleV3_3_HostRootTableIntegral
import NoFourOnACircleV3_3_HostThirdGeometry
import NoFourOnACircleV3_2_ReferenceProduct

/-! # Exact host line-table cardinalities and model kernels -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

theorem line_site_image {c n host} (E : HostPopulation.Construction c n host) (d p : Site) :
    (line n host (point d) (point p)).image loc=((HostTransfer.modelData E).model.line d p).toFinset := by
  rw [HostThird.model_line]
  ext x
  simp only [HostFrozenLine.line,Finset.mem_image,List.mem_toFinset,List.mem_map]
  rfl

theorem total_line_sum {c n host} (E : HostPopulation.Construction c n host) (d p : Site) (f : Site→ℚ) :
    FractionalClipping.total ((HostTransfer.modelData E).model.line d p) f=
      ∑a : line n host (point d) (point p),f (loc a.val) := by
  rw [HostThird.model_line]
  simp only [FractionalClipping.total,List.map_map,Function.comp_def]
  exact (HostFrozenLine.size_sum (fun z=>f (loc z))).symm

theorem line_cardinal {c n host} (E : HostPopulation.Construction c n host) (d p : Site) :
    ((HostTransfer.modelData E).model.line d p).length=Fintype.card (line n host (point d) (point p)) := by
  rw [HostThird.model_line,List.length_map]
  exact HostFrozenLine.line_card.symm

theorem ref_kernel {c n host} (E : HostPopulation.Construction c n host) (i : Index (R n)) (p : Site)
    (x y : line n host (point (direction (R n) i)) (point p)) :
    (HostTransfer.modelData E).model.K (direction (R n) i) (loc x.val) (loc y.val)=K n host E.H (point (direction (R n) i)) x.val y.val := by
  let d:=direction (R n) i
  have id : special d=true ↔ ∃e : JointPattern.Grid.Dir,point d=JointPattern.Grid.dir e := by
    constructor
    · intro sd
      have h : FirstLineGraph.height d=1:=of_decide_eq_true sd
      have one : d∈FirstDirections.heavy 1:=Finset.mem_filter.mpr ⟨(FirstDirections.mem_box _ _).mpr h.le,(Finset.mem_filter.mp (direction_mem _ i)).2⟩
      have ids : FirstDirections.heavy 1 = {((1:ℤ),(0:ℤ)),(0,1),(1,1),(1,-1)} :=by decide
      rw [ids] at one
      simp only [Finset.mem_insert,Finset.mem_singleton] at one
      rcases one with a|a|a|a <;> rw [a] <;> first | exact ⟨.row,rfl⟩ | exact ⟨.column,rfl⟩ | exact ⟨.rising,rfl⟩ | exact ⟨.falling,rfl⟩
    · rintro ⟨e,he⟩;have eq : d=loc (JointPattern.Grid.dir e):=congrArg loc he;rw [eq];cases e <;> rfl
  by_cases h:special d=true
  · change (if special d then _ else (1:ℚ))=(if ∃e : JointPattern.Grid.Dir,point d=JointPattern.Grid.dir e then _ else 1)
    rw [if_pos h,if_pos (id.mp h)]
    exact HostKernel.host_kernel_symmetric E.width (List.mem_toFinset.mp x.prop) (List.mem_toFinset.mp y.prop)
  · change (if special d then _ else (1:ℚ))=(if ∃e : JointPattern.Grid.Dir,point d=JointPattern.Grid.dir e then _ else 1)
    rw [if_neg h,if_neg (fun z=>h (id.mpr z))]

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
