import NoFourOnACircleV3_3_HostThirdOccupancy

/-! # Stochastic host kernels and actual model line sizes -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.PopulationTransfer FirstSource FirstDirections
open RootTestGeometry RootTestVariance HostKernel HostRecords LineRecords
noncomputable section

theorem model_line_point (D : Data) (d p u : ThirdLayer.Site) :
    u ∈ D.model.line d p ↔ point u ∈ line D.n D.host (point d) (point p) := by
  rw [model_line]
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
    subst u
    exact hv
  · intro hu
    exact List.mem_map.mpr ⟨point u, hu, rfl⟩

theorem model_line_nodup (D : Data) (d p : ThirdLayer.Site) : (D.model.line d p).Nodup :=
  (sites_nodup D).filter _

theorem model_self (D : Data) (d p : ThirdLayer.Site) (hp : p ∈ D.sites) : p ∈ D.model.line d p :=
  List.mem_filter.mpr ⟨hp, by simp [aligned]⟩

theorem model_line_length (D : Data) (d p : ThirdLayer.Site) (nz : d ≠ (0,0)) :
    (D.model.line d p).length ≤ D.n := by
  rw [model_line, List.length_map]
  apply (line_length_le D.n D.host (point d) (point p)).trans
  apply line_choice_count
  change d.1 ≠ 0 ∨ d.2 ≠ 0
  by_contra! hz
  exact nz (Prod.ext hz.1 hz.2)

theorem model_direction_nonzero (D : Data) (d : ThirdLayer.Site) (hd : d ∈ D.model.dirs) : d ≠ (0,0) := by
  have fw := (Finset.mem_filter.mp (Finset.mem_toList.mp (show d ∈ inventory (PaperScale.R D.n) from hd))).2.1
  rintro rfl
  simp [FirstDirections.forward] at fw

theorem model_lambda (D : Data) (np : 0 < D.n) (d p : ThirdLayer.Site)
    (hd : d ∈ D.model.dirs) : 0 ≤ D.model.lambda d p ∧ D.model.lambda d p ≤ 1 := by
  have nr : (0:ℚ) < D.n := Nat.cast_pos.mpr np
  refine ⟨div_nonneg (Nat.cast_nonneg _) nr.le, (div_le_one nr).mpr ?_⟩
  exact_mod_cast model_line_length D d p (model_direction_nonzero D d hd)

theorem model_kernel_bounds (D : Data) (hh : 2 < D.H) (d u v : ThirdLayer.Site) :
    0 ≤ D.model.K d u v ∧ D.model.K d u v ≤ D.H := by
  unfold Model.K
  split
  · exact host_kernel_bounds D.n D.host hh _ _ _
  · constructor <;> linarith

theorem model_kernel_symmetric (D : Data) (hh : 2 < D.H) (d p : ThirdLayer.Site)
    {u v : ThirdLayer.Site} (hu : u ∈ D.model.line d p) (hv : v ∈ D.model.line d p) :
    D.model.K d u v = D.model.K d v u := by
  unfold Model.K
  split
  · exact host_kernel_symmetric hh ((model_line_point D d p u).mp hu) ((model_line_point D d p v).mp hv)
  · rfl

theorem model_stochastic (D : Data) (hh : 2 < D.H) (d p : ThirdLayer.Site)
    {u : ThirdLayer.Site} (hu : u ∈ D.model.line d p) :
    average (D.model.line d p) (D.model.K d u) = 1 ∧
      average (D.model.line d p) (fun v => D.model.K d v u) = 1 := by
  have member := (model_line_point D d p u).mp hu
  have nd := line_nodup D.n D.host (point d) (point p)
  have row : average (D.model.line d p) (D.model.K d u) = 1 := by
    cases sp : special d with
    | false =>
      have same : D.model.K d u = fun _ => 1 := by funext v; simp [Model.K, sp]
      rw [same]
      unfold average
      have nn : ((D.model.line d p).length:ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (List.length_pos_of_mem hu).ne'
      simp [FractionalClipping.total, nn]
    | true =>
      rw [model_line]
      unfold average
      simp only [FractionalClipping.total, List.map_map, List.length_map, Function.comp_def, Model.K, sp, if_true]
      change sumF (line D.n D.host (point d) (point p))
        (fun v => kernel D.n D.host D.H (point d) (point u) v) /
          ((line D.n D.host (point d) (point p)).length:ℚ) = 1
      unfold kernel
      rw [same_line member]
      exact normalized_row _ nd D.H member
  refine ⟨row, ?_⟩
  rw [←row]
  unfold average
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  exact model_kernel_symmetric D hh d p hv hu

end
end NoFourCircle.HostThird
