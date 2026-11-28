import NoFourOnACircleV3_3_HostThirdGates
import NoFourOnACircleV3_2_SquareTrials

/-! # Every actual host vacancy parameter is a genuine trial probability -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots ThirdLayer.LocalProbeLoss
open ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open HostKernel HostAxisMass SpecialRanks JointPattern.Grid PaperScale PaperPattern.Rejection
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem kernel_projection_axis (D : Data) (e : Key) (s : ℤ) :
    kernelProjection D e s=(∑k∈Finset.range (2*D.n),
      HostAxisMass.slice D.n D.host e k (sliceLabel D.n e k s) D.H)/(D.n:ℚ)^2 := by
  rw [kernelProjection,physical_partition]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  unfold kernel
  rw [←fiber_eq_line hp]

theorem kernel_projection_bound (D : Data) (np : 0<D.n) (hh : 2<D.H) (e : Key) (s : ℤ) :
    kernelProjection D e s≤D.density+4*D.H/D.n := by
  rw [kernel_projection_axis]
  have b := div_le_div_of_nonneg_right (HostAxisMass.axis_bound D.n D.host e (fun k=>sliceLabel D.n e k s) hh) (sq_nonneg (D.n:ℚ))
  apply b.trans_eq
  unfold Data.density
  have nn : (D.n:ℚ)≠0 := Nat.cast_ne_zero.mpr np.ne'
  field_simp

theorem occupancy_uniform (D : Data) (win : Window D.n) (np : 0<D.n) (hh : 2<D.H)
    (aa : 0≤D.α ∧ D.α≤1) (bb : 0≤D.β ∧ D.β≤1) (a : Axis) :
    0≤D.occupancy a ∧ D.occupancy a≤D.α*D.β*(1+4*D.H/D.n) := by
  refine ⟨occupancy_nonnegative D hh aa.1 bb.1 a,?_⟩
  let B := reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (R D.n)) a
  have ab := mul_nonneg aa.1 bb.1
  have edge : 0≤4*D.H/D.n := by positivity
  by_cases non : B.Nonempty
  · obtain ⟨i,s,ax⟩ := represented (non.mono (reflected_subset D a))
    let d := direction (R D.n) i
    have hd : d∈D.model.dirs := List.get_mem ..
    cases sp : special d with
    | false =>
      have count : D.model.pairDensity (commonAxis i s)≤1 :=
        (pair_ratio D win np i s).trans (min_le_left ..)
      have occ : D.occupancy (commonAxis i s)=D.α*D.β*D.model.pairDensity (commonAxis i s) := by
        unfold Data.occupancy
        have one g (hg : g∈reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (R D.n)) (commonAxis i s)) :=
          ordinary_axis_kernel D win.positiveR i sp s g hg
        simp_rw [Finset.sum_congr rfl (fun g hg=>congrArg (fun x:ℚ=>(D.α/D.n)*(D.β/D.n)*x) (one g hg))]
        simp only [mul_one,Finset.sum_const,nsmul_eq_mul]
        change _=D.α*D.β*(_/(D.n:ℚ)^2)
        ring
      rw [ax,occ]
      exact (mul_le_of_le_one_right ab count).trans (le_mul_of_one_le_right ab (by linarith))
    | true =>
      have hm := (model_special_order D win.positiveR).mem_iff.mp (List.mem_filter.mpr ⟨hd,sp⟩)
      obtain ⟨e,_,eq⟩ := List.mem_map.mp hm
      have de : point d=dir e := (congrArg point eq).symm
      obtain ⟨g,hg⟩ := non
      have pts := (mem_pairs ..).mp hg
      have p := (mem_sites D _).mp (List.mem_toFinset.mp pts.1)
      have q := (mem_sites D _).mp (List.mem_toFinset.mp pts.2.1)
      have pair := (MomentVacancy.pair_character i s _ _ p.1 q.1).mpr
        ⟨fun same=>pts.2.2.1 (point_inj same.symm),pts.2.2.2.2.trans ax⟩
      have real := ReflectionCount.pair_mem pair
      have along : parallel (dir e) (point g.1) (point g.2) := by
        have z := real.2.2.2.1
        change parallel (point d) (point g.2) (point g.1) at z
        rw [de] at z
        unfold parallel at z ⊢
        linarith
      have hp : point g.1∈allowed D.n D.host := List.mem_filter.mpr ⟨p.1,decide_eq_true p.2⟩
      have hq : point g.2∈line D.n D.host (dir e) (point g.1) := (mem_line ..).mpr ⟨q.1,along,q.2⟩
      obtain ⟨t,_,polar⟩ := host_polar_label D e _ _ hp hq
      have axis := host_physical_bisector D win.positiveR e _ _ p.1 hq
        (fun same=>pts.2.2.1 (point_inj same.symm))
      rw [polar] at axis
      have actual : a=Pools.axis (dir e) (SpecialProjection.label D.n e t) := pts.2.2.2.2.symm.trans axis
      rw [actual]
      exact (occupancy_le_projection D win.positiveR hh aa.1 bb.1 e t).trans
        (mul_le_mul_of_nonneg_left ((kernel_projection_bound D np hh e t).trans (add_le_add (density_bounds D).2 le_rfl)) ab)
  · have empty := Finset.not_nonempty_iff_eq_empty.mp non
    have zero : D.occupancy a=0 := by change (∑g∈B,_)=0; rw [empty,Finset.sum_empty]
    rw [zero]
    exact mul_nonneg ab (by linarith)

/-- The source intensity slack absorbs the boundary term, uniformly in
all host masks and all geometric axes. -/
theorem table_probability (D : Data) (win : Window D.n) (np : 0<D.n) (hh : 2<D.H)
    (aa : 0≤D.α ∧ D.α≤1) (bb : 0≤D.β ∧ D.β≤1)
    {u : ℝ} (up : 0≤u) (gap : (D.α:ℝ)≤1-2*u) (small : 4*(D.H:ℝ)≤(D.n:ℝ)*u)
    (a : Axis) : 0≤D.occupancy a ∧ D.occupancy a≤1 := by
  have lim := occupancy_uniform D win np hh aa bb a
  refine ⟨lim.1,lim.2.trans ?_⟩
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  have nr : (0:ℝ)<D.n := Nat.cast_pos.mpr np
  have ratio := (div_le_iff₀ nr).mpr (small.trans_eq (mul_comm ..))
  have ab : (D.α:ℝ)*(D.β:ℝ)≤(D.α:ℝ) := by exact_mod_cast mul_le_of_le_one_right aa.1 bb.2
  have ab1 : (D.α:ℝ)*(D.β:ℝ)≤1 := ab.trans (by exact_mod_cast aa.2)
  have non : 0≤4*(D.H:ℝ)/(D.n:ℝ) := by
    have h : (0:ℝ)<D.H := by exact_mod_cast (lt_trans (by norm_num) hh)
    positivity
  have p := mul_le_of_le_one_left non ab1
  linarith only [p,ratio,ab,gap,up]

end
end NoFourCircle.HostThird
