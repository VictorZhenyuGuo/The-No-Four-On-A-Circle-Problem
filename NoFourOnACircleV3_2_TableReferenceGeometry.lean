import NoFourOnACircleV3_2_NaturalRootTable
import NoFourOnACircleV3_2_ReferenceProduct

/-! # Geometric equivalence between each reference line table and its merged slot -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem site_in_grid {n : ℕ} (u : GridPoint) (hu : u∈squarePoints n) : loc u∈grid n := by
  obtain ⟨j,rfl⟩:=(board_label n u).mp hu
  let v:=finProdFinEquiv.symm j
  exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨v.1.val,Finset.mem_range.mpr v.1.isLt,rfl⟩,
    Finset.mem_image.mpr ⟨v.2.val,Finset.mem_range.mpr v.2.isLt,rfl⟩⟩

theorem line_site_image {c n} (E : Construction c n) (d p : Site) :
    (line n (point d) (point p)).image loc=((model E).line d p).toFinset := by
  ext x
  constructor
  · intro hx;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨board,al⟩:=List.mem_filter.mp (List.mem_toFinset.mp hz)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨Finset.mem_toList.mpr (site_in_grid z board),al⟩)
  · intro hx;obtain ⟨board,al⟩:=List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact Finset.mem_image.mpr ⟨point x,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨grid_point (Finset.mem_toList.mp board),al⟩),rfl⟩

theorem total_line_sum {c n} (E : Construction c n) (d p : Site) (f : Site→ℚ) :
    FractionalClipping.total ((model E).line d p) f=∑a : line n (point d) (point p),f (loc a.val) := by
  let L:=(model E).line d p
  have nd : L.Nodup:=(grid n).nodup_toList.filter _
  change (List.map f L).sum=_
  rw [←List.sum_toFinset f nd,Finset.sum_coe_sort (line n (point d) (point p)) (fun z=>f (loc z))]
  change (((model E).line d p).toFinset.sum f)=_
  rw [←line_site_image E d p,Finset.sum_image]
  intro a _ b _ eq;exact congrArg point eq

theorem line_cardinal {c n} (E : Construction c n) (d p : Site) :
    ((model E).line d p).length=Fintype.card (line n (point d) (point p)) := by
  have nd : ((model E).line d p).Nodup:=(grid n).nodup_toList.filter _
  have inj : Function.Injective loc:=fun a b eq=>congrArg point eq
  rw [←List.toFinset_card_of_nodup nd,←line_site_image E d p,Finset.card_image_of_injective _ inj,Fintype.card_coe]

theorem ref_kernel {c n} (E : Construction c n) (i : Index (R n)) (p : Site)
    (x y : line n (point (direction (R n) i)) (point p)) :
    (model E).K (direction (R n) i) (loc x.val) (loc y.val)=K n E.H (point (direction (R n) i)) x.val y.val := by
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
    exact symmetry E.H E.width x.prop y.prop
  · change (if special d then _ else (1:ℚ))=(if ∃e : JointPattern.Grid.Dir,point d=JointPattern.Grid.dir e then _ else 1)
    rw [if_neg h,if_neg (fun z=>h (id.mpr z))]

end
end NoFourCircle.ThirdLayer.MergedRootLines
