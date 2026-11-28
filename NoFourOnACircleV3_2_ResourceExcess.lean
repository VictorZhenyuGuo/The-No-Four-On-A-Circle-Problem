import NoFourOnACircleV3_2_ClippingMoments

/-! # Expected amount trimmed at one represented line or bisector -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy FractionalClipping
noncomputable section
attribute [local instance] Classical.propDecidable

theorem atom_mass {c n} (E : Construction c n) :
    let X:=asExperiment E
    total X.atoms.toList X.law.mass=1:=by
  intro X;rw [total_atoms]
  simpa only [mul_one] using (atom_sum E (fun _=>1)).trans (by simpa only [mul_one] using E.population.total)

theorem excess_rescale (n : ℕ) (np : 0<n) (Z cap : ℚ) :
    excess Z ((n:ℚ)*cap)=(n:ℚ)*excess (Z/n) cap:=by
  have hn : 0<(n:ℚ):=by exact_mod_cast np
  unfold excess
  rw [mul_max_of_nonneg _ _ hn.le,mul_zero,mul_sub,mul_div_cancel₀ _ hn.ne']

def rootError {c n} (E : Construction c n) : ℚ:=6/E.H^10

theorem root_error_scale {c n} (E : Construction c n) :
    0<rootError E ∧ (rootError E)^2=36*tolerance E:=by
  have hh : 0<E.H:=by linarith only [E.width]
  refine ⟨div_pos (by norm_num) (pow_pos hh _),?_⟩
  unfold rootError tolerance
  ring

theorem line_excess {c n} (E : Construction c n) (w : MomentPaperWindow E) (cmp : physicalComparison E)
    (i : Index (R n)) (p : Site) (pg : p∈grid n) (θ δ : ℚ) (ep : 0≤δ)
    (bound : ∀F,feasibleLine n (direction (R n) i) p F →
      (model E).lineReference (direction (R n) i) p F≤min 2 (θ+δ)) :
    let X:=asExperiment E; let d:=direction (R n) i
    total X.atoms.toList (fun o=>X.law.mass o*excess (lineObs E d p o) θ)≤δ+rootError E:=by
  intro X d
  obtain ⟨rp,rs⟩:=root_error_scale E
  apply expected_excess _ _ _ (lineCenter E d p) _ _ _ (fun o _=>E.population.nonneg o) (atom_mass E) rp ep
  · intro o _
    rw [show lineCenter E d p o=(model E).lineReference d p (siteRecord (observed E (point d) (point p) o)) by
      unfold lineCenter;rw [line_decode E i p o]]
    exact (bound _ (table_feasibility d p _ (observed_distinct E i p o))).trans (min_le_right ..)
  · rw [rs]
    convert frozen_mse E w cmp i p pg 2 (by norm_num) (fun F hz=>(bound F hz).trans (min_le_left ..)) using 1
    norm_num

def axisObs {c n} (E : Construction c n) (a : Axis) (o : E.population.Ω) : ℚ:=
  let m:=model E;let X:=asExperiment E
  axisLoad m.heavy (X.first o) (X.second o) m.grid (m.raw (X.first o) (X.second o)) a/n

theorem axis_excess {c n} (E : Construction c n) (w : MomentPaperWindow E) (cmp : physicalComparison E)
    (i : Index (R n)) (p u : Site) (ne : u≠p) (al : aligned (direction (R n) i) p u=true)
    (θ δ : ℚ) (ep : 0≤δ)
    (bound : (model E).axisReference (direction (R n) i) (ProbeGraph.axisOf p u)≤min 2 (θ+δ)) :
    let X:=asExperiment E; let a:=ProbeGraph.axisOf p u
    total X.atoms.toList (fun o=>X.law.mass o*excess (axisObs E a o) θ)≤δ+rootError E:=by
  intro X a
  let m:=model E;let d:=direction (R n) i;let V:=m.axisReference d a
  let I (o : E.population.Ω):=ThirdLayer.vacancy m.heavy (X.first o) (X.second o) a
  have v0 : 0≤V:=axis_load_nonnegative E w d a
  have v2 : V≤2:=bound.trans (min_le_left ..)
  obtain ⟨rp,rs⟩:=root_error_scale E
  apply expected_excess _ _ _ (fun o=>I o*V) _ _ _ (fun o _=>E.population.nonneg o) (atom_mass E) rp ep
  · intro o _
    have z : I o≤1:=by unfold I ThirdLayer.vacancy;split <;> norm_num
    exact ((mul_le_mul_of_nonneg_right z v0).trans_eq (one_mul V)).trans (bound.trans (min_le_right ..))
  · rw [rs]
    have hd : d∈m.dirs:=List.get_mem ..
    have b:=m.axis_mse_of_comparison X.atoms.toList X.law.mass X.first X.second (tolerance E) (feasibleLine n) cmp hd al ne v0
    apply b.trans
    have ε : 0≤tolerance E:=by unfold tolerance;exact div_nonneg zero_le_one (pow_nonneg (by linarith only [E.width]) _)
    apply mul_le_mul_of_nonneg_right _ ε
    change 1+2*V+V^2≤36
    nlinarith only [v2,mul_nonneg (sub_nonneg.mpr v2) (show 0≤2+V by linarith only [v0])]

end
end NoFourCircle.ThirdLayer.MergedRootLines
