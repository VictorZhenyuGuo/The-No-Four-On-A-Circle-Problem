import NoFourOnACircleV3_3_HostThirdClippingMoments

/-! # Expected clipping loss of each represented actual host resource -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.FixedOrder ThirdLayer.PopulationTransfer ThirdLayer.HostMergedRootLines
open ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots HostFrozenLine FirstSource FirstDirections
open RootTestGeometry RootTestVariance PaperScale JointPattern.Grid FractionalClipping
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem atom_mass {c n host} (E : HostPopulation.Construction c n host) :
    total (HostTransfer.atoms E).toList E.population.mass=1 := by
  rw [ThirdLayer.MergedRootLines.total_atoms]
  exact HostTransfer.atoms_total E

theorem prefactor_scale (D : Data) (w : LoadWindow D) : 1≤2*D.prefactor ∧ 2*D.prefactor≤2 := by
  have h:=prefactor_and_mass D w.density (density_bounds D).2
  constructor <;> linarith only [h.1,h.2.1]

def rootError {c n host} (E : HostPopulation.Construction c n host) : ℚ:=12/E.H^10

theorem root_error_scale {c n host} (E : HostPopulation.Construction c n host) :
    0<rootError E ∧ (rootError E)^2=144*momentTolerance E := by
  have hh : 0<E.H:=by linarith only [E.width]
  refine ⟨div_pos (by norm_num) (pow_pos hh _),?_⟩
  unfold rootError momentTolerance
  ring

def actualLineObs {c n host} (E : HostPopulation.Construction c n host) (d p : Site) (o : E.population.Ω) : ℚ :=
  2*(HostTransfer.modelData E).prefactor*lineObs E d p o

theorem line_excess {c n host} (E : HostPopulation.Construction c n host)
    (w : LoadWindow (HostTransfer.modelData E)) (cmp : physicalComparison E)
    (i : Index (R n)) (p : Site) (pg : p∈(HostTransfer.modelData E).sites) (θ δ : ℚ) (ep : 0≤δ)
    (bound : ∀F,feasibleHostLine (HostTransfer.modelData E) (direction (R n) i) p F →
      (HostTransfer.modelData E).lineReference (direction (R n) i) p F≤min 2 (θ+δ)) :
    let d:=direction (R n) i
    total (HostTransfer.atoms E).toList (fun o=>E.population.mass o*excess (actualLineObs E d p o) θ)≤δ+rootError E := by
  intro d
  let D:=HostTransfer.modelData E
  let a:=2*D.prefactor
  have sc:=prefactor_scale D w
  have an : 0≤a:=by dsimp only [a];linarith only [sc.1]
  have nn : 0≤momentTolerance E:=by unfold momentTolerance;positivity
  obtain ⟨rp,rs⟩:=root_error_scale E
  have centerCap (F) (hf : feasibleHostLine D d p F) : D.model.lineReference d p F≤2 := by
    have z:=model_line_nonnegative D w d p F
    have mono:=le_mul_of_one_le_left z sc.1
    exact mono.trans ((bound F hf).trans (min_le_left ..))
  have mse:=frozen_mse E w cmp i p pg 2 (by norm_num) centerCap
  have identity :
      total (HostTransfer.atoms E).toList (fun o=>E.population.mass o*(actualLineObs E d p o-a*lineCenter E d p o)^2)=
      a^2*total (HostTransfer.atoms E).toList (fun o=>E.population.mass o*(lineObs E d p o-lineCenter E d p o)^2) := by
    rw [ThirdLayer.MergedRootLines.total_atoms,ThirdLayer.MergedRootLines.total_atoms,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    change E.population.mass o*(a*lineObs E d p o-a*lineCenter E d p o)^2=_
    ring
  apply expected_excess _ _ _ (fun o=>a*lineCenter E d p o) _ _ _
    (fun o _=>E.population.nonneg o) (atom_mass E) rp ep
  · intro o _
    have feas:=table_feasibility D d p (HostFrozenLine.observed E (point d) (point p) o) (observed_distinct E i p o)
    have cap:=(bound _ feas).trans (min_le_right ..)
    dsimp only [d] at cap
    rw [line_decode] at cap
    exact cap
  · rw [rs,identity]
    have ap : a^2≤4 := by nlinarith only [sc.1,sc.2]
    exact (mul_le_mul_of_nonneg_left mse (sq_nonneg a)).trans
      (by norm_num; nlinarith only [mul_le_mul_of_nonneg_right ap nn])

def axisObs {c n host} (E : HostPopulation.Construction c n host) (a : Axis) (o : E.population.Ω) : ℚ :=
  let D:=HostTransfer.modelData E
  axisLoad D.model.heavy (HostTransfer.first E o) (HostTransfer.second E o) D.sites
    (D.model.raw (HostTransfer.first E o) (HostTransfer.second E o)) a/n

def actualAxisObs {c n host} (E : HostPopulation.Construction c n host) (a : Axis) (o : E.population.Ω) : ℚ :=
  2*(HostTransfer.modelData E).prefactor*axisObs E a o

theorem axis_excess {c n host} (E : HostPopulation.Construction c n host)
    (w : LoadWindow (HostTransfer.modelData E)) (cmp : physicalComparison E)
    (i : Index (R n)) (p u : Site) (ne : u≠p) (al : aligned (direction (R n) i) p u=true)
    (θ δ : ℚ) (ep : 0≤δ)
    (bound : (HostTransfer.modelData E).axisReference (direction (R n) i) (ProbeGraph.axisOf p u)≤min 2 (θ+δ)) :
    let ax:=ProbeGraph.axisOf p u
    total (HostTransfer.atoms E).toList (fun o=>E.population.mass o*excess (actualAxisObs E ax o) θ)≤δ+rootError E := by
  intro ax
  let D:=HostTransfer.modelData E
  let m:=D.model
  let d:=direction (R n) i
  let a:=2*D.prefactor
  let V:=m.axisReference d ax
  let I (o : E.population.Ω):=ThirdLayer.vacancy m.heavy (HostTransfer.first E o) (HostTransfer.second E o) ax
  have sc:=prefactor_scale D w
  have an : 0≤a:=by dsimp only [a];linarith only [sc.1]
  have v0 : 0≤V:=model_axis_nonnegative D w d ax
  have v2 : V≤2:=(le_mul_of_one_le_left v0 sc.1).trans (bound.trans (min_le_left ..))
  obtain ⟨rp,rs⟩:=root_error_scale E
  apply expected_excess _ _ _ (fun o=>a*(I o*V)) _ _ _
    (fun o _=>E.population.nonneg o) (atom_mass E) rp ep
  · intro o _
    have z : I o≤1:=by unfold I ThirdLayer.vacancy;split <;> norm_num
    have le:=(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right z v0) an).trans_eq (by rw [one_mul])
    exact le.trans (bound.trans (min_le_right ..))
  · rw [rs]
    have hd : d∈m.dirs:=List.get_mem ..
    have mse:=m.axis_mse_of_comparison (HostTransfer.atoms E).toList E.population.mass
      (HostTransfer.first E) (HostTransfer.second E) (momentTolerance E) (feasibleHostLine D) cmp hd al ne v0
    have nn : 0≤momentTolerance E:=by unfold momentTolerance;positivity
    have poly : 1+2*V+V^2≤36 := by
      nlinarith only [v2,mul_nonneg (sub_nonneg.mpr v2) (show 0≤2+V by linarith only [v0])]
    have bounded:=mse.trans (mul_le_mul_of_nonneg_right poly nn)
    have identity :
        total (HostTransfer.atoms E).toList (fun o=>E.population.mass o*(actualAxisObs E ax o-a*(I o*V))^2)=
        a^2*total (HostTransfer.atoms E).toList (fun o=>E.population.mass o*(axisObs E ax o-I o*V)^2) := by
      rw [ThirdLayer.MergedRootLines.total_atoms,ThirdLayer.MergedRootLines.total_atoms,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      change E.population.mass o*(a*axisObs E ax o-a*(I o*V))^2=_
      ring
    rw [identity]
    have ap : a^2≤4 := by nlinarith only [sc.1,sc.2]
    exact (mul_le_mul_of_nonneg_left bounded (sq_nonneg a)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right ap nn])

end
end NoFourCircle.HostThird
