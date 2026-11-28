import NoFourOnACircleV3_3_HostThirdSpecial
import NoFourOnACircleV3_2_SpreadMajorant

/-! # Full geometric carrier sums for reranked host kernels -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.PopulationTransfer ThirdLayer.TwoAxisRoots ThirdLayer.ThirdSpread
open FirstSource FirstDirections RootTestGeometry RootTestVariance JointPattern.Grid SpecialRanks
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem special_kernel_zero_root (D : Data) (d p u : Site) (sp : special d=true) (off : p∉D.sites) :
    D.model.K d p u=0 := by
  unfold Model.K
  rw [if_pos sp]
  change HostKernel.kernel D.n D.host D.H (point d) (point p) (point u)=0
  unfold HostKernel.kernel HostKernel.rankKernel
  apply if_neg
  intro both
  have hp:=(HostKernel.mem_line ..).mp both.1
  exact off ((mem_sites D p).mpr ⟨hp.1,hp.2.2⟩)

theorem special_kernel_zero_mark (D : Data) (d p u : Site) (sp : special d=true) (off : u∉D.sites) :
    D.model.K d p u=0 := by
  unfold Model.K
  rw [if_pos sp]
  change HostKernel.kernel D.n D.host D.H (point d) (point p) (point u)=0
  unfold HostKernel.kernel HostKernel.rankKernel
  apply if_neg
  intro both
  have hp:=(HostKernel.mem_line ..).mp both.2
  exact off ((mem_sites D u).mpr ⟨hp.1,hp.2.2⟩)

theorem special_geometric_kernel_sum (D : Data) (hh : 2<D.H) (d p : Site)
    (sp : special d=true) (nz : d≠(0,0)) :
    (∑u∈supportLine D.n d p,D.model.K d p u)≤(D.n:ℚ) := by
  by_cases hp : p∈D.sites
  · have pp:=model_self D d p hp
    have mean:=(model_stochastic D hh d p pp).1
    unfold LineRecords.average at mean
    have nn : ((D.model.line d p).length:ℚ)≠0 := Nat.cast_ne_zero.mpr (List.length_pos_of_mem pp).ne'
    have row:=(div_eq_iff nn).mp mean
    have sub : (D.model.line d p).toFinset⊆supportLine D.n d p := by
      intro u hu
      have h:=List.mem_filter.mp (List.mem_toFinset.mp hu)
      exact Finset.mem_filter.mpr ⟨site_grid D h.1,h.2⟩
    have same : (∑u∈(D.model.line d p).toFinset,D.model.K d p u)=∑u∈supportLine D.n d p,D.model.K d p u := by
      apply Finset.sum_subset sub
      intro u hu no
      apply special_kernel_zero_mark D d p u sp
      intro yes
      exact no (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨yes,(Finset.mem_filter.mp hu).2⟩))
    rw [←same,List.sum_toFinset _ (model_line_nodup D d p)]
    change FractionalClipping.total (D.model.line d p) (D.model.K d p)≤_
    rw [row,one_mul]
    exact_mod_cast model_line_length D d p nz
  · simp_rw [special_kernel_zero_root D d p _ sp hp]
    simp

theorem full_geometric_kernel_sum (D : Data) (hh : 2<D.H) (e : Dir) (p : Site) :
    (∑u∈supportLine D.n (loc (dir e)) p,D.model.K (loc (dir e)) p u)≤(D.n:ℚ) := by
  apply special_geometric_kernel_sum D hh
  · cases e <;> rfl
  · cases e <;> decide

end
end NoFourCircle.HostThird
