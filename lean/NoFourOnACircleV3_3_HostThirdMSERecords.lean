import NoFourOnACircleV3_3_HostThirdFeasible
import NoFourOnACircleV3_3_HostThirdRaw
import NoFourOnACircleV3_3_HostFrozenPhysicalTable
import NoFourOnACircleV3_2_MSERecords

/-! # Exact observed host records for the mean-square clipping argument -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.FixedOrder ThirdLayer.PopulationTransfer ThirdLayer.HostMergedRootLines
open ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots HostFrozenLine FirstSource FirstDirections
open RootTestGeometry RootTestVariance PaperScale JointPattern.Grid FractionalClipping
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem line_decode {c n host} (E : HostPopulation.Construction c n host) (i : Index (R n)) (p : Site) (o : E.population.Ω) :
    let b:=direction (R n) i
    siteRecord (HostFrozenLine.observed E (point b) (point p) o)=
      actualRecord b p (HostTransfer.first E o) (HostTransfer.second E o) := by
  intro b
  have mem : key p i∈merged p p {i} ∅:=by simp [merged,face]
  have convertRoot (z : Site) (same : z=p) :
      siteRecord (HostFrozenLine.observed E (point b) (point z) o)=actualRecord b p (HostTransfer.first E o) (HostTransfer.second E o) →
      siteRecord (HostFrozenLine.observed E (point b) (point p) o)=actualRecord b p (HostTransfer.first E o) (HostTransfer.second E o) := by subst z;exact id
  exact convertRoot (pivot p p {i} (key p i)) (by simp [pivot]) (observed_table_record E p p p {i} ∅ i mem o)

theorem table_feasibility (D : Data) (b p : Site)
    (v : Option (HostFrozenLine.line D.n D.host (point b) (point p))×Option (HostFrozenLine.line D.n D.host (point b) (point p)))
    (dis : ∀u,v.1=some u→v.2≠some u) : feasibleHostLine D b p (siteRecord v) := by
  have place (z : HostFrozenLine.line D.n D.host (point b) (point p)) :
      loc z.val∈D.sites.toFinset.filter (fun x=>aligned b p x=true) := by
    have mem := (HostKernel.mem_line ..).mp (List.mem_toFinset.mp z.prop)
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr ((mem_sites D _).mpr ?_),?_⟩
    · exact ⟨mem.1,mem.2.2⟩
    · change decide (parallel (point b) (point p) z.val)=true
      exact decide_eq_true mem.2.1
  rcases v with ⟨a,t⟩
  cases a <;> cases t <;> simp_all [feasibleHostLine,siteRecord,supportedRecord,ThirdLayer.MergedRootLines.distinctRecord,unpackRecord]
  rename_i x y
  intro eq;apply dis;exact Subtype.ext (congrArg point eq)

theorem observed_distinct {c n host} (E : HostPopulation.Construction c n host) (i : Index (R n)) (p : Site) (o : E.population.Ω) :
    let d:=point (direction (R n) i);let t:=HostFrozenLine.observed E d (point p) o
    ∀u,t.1=some u→t.2≠some u := by
  intro d t u old new
  have hd : d∈dirs (R n):=List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
  have v:=HostFrozenLine.observed_hits E d (point p) hd o u
  have h:=HostPopulation.joint_support E.window E.positive host E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support o
  exact Finset.disjoint_left.mp h.1.1 (List.mem_toFinset.mpr (v.1.mp old)) (List.mem_toFinset.mpr (v.2.mp new))

theorem model_reference_nonnegative (D : Data) (w : LoadWindow D) (p : Site) (hp : p∈D.sites) (r : Policy) :
    0≤D.model.reference p r := by
  have f:=(prefactor_and_mass D w.density (density_bounds D).2).1
  have scale : 0<2*D.prefactor := by linarith only [f]
  exact nonneg_of_mul_nonneg_right (reference_nonnegative D w p hp r) scale

theorem model_line_nonnegative (D : Data) (w : LoadWindow D) (d p : Site) (F : LineRecords.Record Site) :
    0≤D.model.lineReference d p F :=
  div_nonneg (ThirdLayer.MergedRootLines.total_nonnegative _ _
    (fun u hu=>model_reference_nonnegative D w u (List.mem_filter.mp hu).1 _)) (Nat.cast_nonneg _)

theorem model_axis_nonnegative (D : Data) (w : LoadWindow D) (d : Direction) (a : Axis) :
    0≤D.model.axisReference d a := by
  apply div_nonneg _ (sq_nonneg _)
  apply ThirdLayer.MergedRootLines.total_nonnegative
  intro p hp
  apply ThirdLayer.MergedRootLines.total_nonnegative
  intro u _
  split
  · exact add_nonneg (mul_nonneg w.first.1 (model_reference_nonnegative D w p hp _))
      (mul_nonneg w.second.1 (model_reference_nonnegative D w p hp _))
  · exact le_rfl

end
end NoFourCircle.HostThird
