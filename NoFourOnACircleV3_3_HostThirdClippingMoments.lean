import NoFourOnACircleV3_3_HostThirdMSERecords
import NoFourOnACircleV3_3_HostVacancyLaw
import NoFourOnACircleV3_2_ResourceExcess

/-! # Host mean-square bounds from the actual population comparison -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.FixedOrder ThirdLayer.PopulationTransfer ThirdLayer.HostMergedRootLines
open ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots HostFrozenLine FirstSource FirstDirections
open RootTestGeometry RootTestVariance PaperScale JointPattern.Grid FractionalClipping
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def momentTolerance {c n host} (E : HostPopulation.Construction c n host) : ℚ := 1/E.H^20

abbrev physicalComparison {c n host} (E : HostPopulation.Construction c n host) :=
  let D:=HostTransfer.modelData E
  D.model.MomentComparison (HostTransfer.atoms E).toList E.population.mass
    (HostTransfer.first E) (HostTransfer.second E) (momentTolerance E) (feasibleHostLine D)

def lineObs {c n host} (E : HostPopulation.Construction c n host) (d p : Site) (o : E.population.Ω) :=
  total ((HostTransfer.modelData E).model.line d p)
    ((HostTransfer.modelData E).model.actual (HostTransfer.first E o) (HostTransfer.second E o))/(n:ℚ)

def lineCenter {c n host} (E : HostPopulation.Construction c n host) (d p : Site) (o : E.population.Ω) :=
  (HostTransfer.modelData E).model.lineReference d p
    (actualRecord d p (HostTransfer.first E o) (HostTransfer.second E o))

theorem frozen_mse {c n host} (E : HostPopulation.Construction c n host) (w : LoadWindow (HostTransfer.modelData E)) (cmp : physicalComparison E)
    (i : Index (R n)) (p : Site) (pg : p∈(HostTransfer.modelData E).sites) (C : ℚ) (pos : 0≤C)
    (cap : ∀F, feasibleHostLine (HostTransfer.modelData E) (direction (R n) i) p F → ((HostTransfer.modelData E).model).lineReference (direction (R n) i) p F≤C) :
    let d:=direction (R n) i
    FractionalClipping.total (HostTransfer.atoms E).toList (fun o=>E.population.mass o*(lineObs E d p o-lineCenter E d p o)^2)≤
      4*(1+C)^2*momentTolerance E:=by
  intro d
  let m:=(HostTransfer.modelData E).model
  let L:=HostFrozenLine.line n host (point d) (point p)
  let V:=Option L×Option L
  let permitted (v : V):=∀u,v.1=some u→v.2≠some u
  let T:=Finset.univ.filter permitted
  let O (o : E.population.Ω) : V := HostFrozenLine.observed E (point d) (point p) o
  let D (v : V):=m.lineReference d p (siteRecord v)
  let Z:=lineObs E d p
  let scale (v : V):=(1/(n:ℚ))^recordSize (siteRecord v)
  let err:=momentTolerance E
  let A (o : E.population.Ω) (v : V) : ℚ:=E.population.mass o*(if O o=v then (Z o-D v)^2 else 0)
  have hd : d∈m.dirs:=List.get_mem ..
  have hp : p∈m.grid:=pg
  have en : 0≤err:=by dsimp [err,momentTolerance];exact div_nonneg zero_le_one (pow_nonneg (by linarith only [E.width]) _)
  have dec (o) : siteRecord (O o)=actualRecord d p (HostTransfer.first E o) (HostTransfer.second E o):=line_decode E i p o
  have lim (v) (hv : v∈T) : (∑o∈HostTransfer.atoms E,A o v)≤scale v*((1+C)^2*err):=by
    let F:=siteRecord v
    have ok : feasibleHostLine (HostTransfer.modelData E) d p F:=table_feasibility (HostTransfer.modelData E) d p v (Finset.mem_filter.mp hv).2
    have dn : 0≤D v:=model_line_nonnegative (HostTransfer.modelData E) w d p F
    have maxD : D v≤C:=cap F ok
    have q:=Model.line_mse_of_comparison m (HostTransfer.atoms E).toList E.population.mass (HostTransfer.first E) (HostTransfer.second E) err (feasibleHostLine (HostTransfer.modelData E)) cmp hd hp ok dn
    dsimp only at q
    have eq1 : (∑o∈HostTransfer.atoms E,A o v)=FractionalClipping.total (HostTransfer.atoms E).toList (fun o=>E.population.mass o*
        (if actualRecord d p (HostTransfer.first E o) (HostTransfer.second E o)=F then (Z o-D v)^2 else 0)):=by
      rw [ThirdLayer.MergedRootLines.total_atoms];apply Finset.sum_congr rfl;intro o _
      simp only [A,F,←dec,site_record_injective.eq_iff]
    rw [eq1]
    apply q.trans
    have factor : 1+2*D v+(D v)^2≤(1+C)^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr maxD) (show 0≤2+C+D v by linarith only [dn,pos])]
    have sc : 0≤scale v:=by dsimp only [scale];positivity
    change (1+2*D v+(D v)^2)*((1/(n:ℚ))^(ThirdLayer.MergedRootLines.recordMarks F).length*err)≤_
    rw [ThirdLayer.MergedRootLines.mark_scale]
    have eq : 1/(n:ℚ)^recordSize F=scale v:=by simp only [scale,F,one_div,inv_pow]
    rw [eq]
    exact (mul_le_mul_of_nonneg_right factor (mul_nonneg sc en)).trans_eq (by ring)
  have nn (v : V) : 0≤scale v:=by dsimp only [scale];positivity
  have len : L.card≤n := by
    have q:=model_line_length (HostTransfer.modelData E) d p (model_direction_nonzero _ d hd)
    rw [model_line,List.length_map] at q
    exact (List.toFinset_card_le _).trans q
  have budget : (∑v∈T,scale v)≤4:=(Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _=>nn v)).trans (ThirdLayer.MergedRootLines.record_scales L E.positive len)
  have splitObs (o) : E.population.mass o*(Z o-lineCenter E d p o)^2=∑v∈T,A o v:=by
    have mem : O o∈T:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,observed_distinct E i p o⟩
    have single : (∑v∈T,A o v)=A o (O o):=Finset.sum_eq_single _ (fun b _ neq=>by simp [A,Ne.symm neq]) (fun absent=>False.elim (absent mem))
    rw [single]
    simp only [A,if_true]
    rw [show D (O o)=lineCenter E d p o by unfold D lineCenter;rw [dec]]
  rw [ThirdLayer.MergedRootLines.total_atoms]
  change (∑o∈HostTransfer.atoms E,E.population.mass o*(Z o-lineCenter E d p o)^2)≤_
  simp_rw [splitObs]
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum lim).trans
  rw [←Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right budget (mul_nonneg (sq_nonneg _) en)).trans_eq (by ring)

end
end NoFourCircle.HostThird
