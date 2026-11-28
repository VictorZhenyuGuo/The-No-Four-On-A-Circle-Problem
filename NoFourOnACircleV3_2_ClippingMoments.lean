import NoFourOnACircleV3_2_ModelComparison
import NoFourOnACircleV3_2_MSERecords
import NoFourOnACircleV3_2_LoadNonnegative

/-! # Mean square error and expected excess of a physical third-layer load -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev physicalComparison {c n} (E : Construction c n) :=
  let X:=asExperiment E
  (model E).MomentComparison X.atoms.toList X.law.mass X.first X.second (tolerance E) (feasibleLine n)

def lineObs {c n} (E : Construction c n) (d p : Site) (o : E.population.Ω) :=
  let X:=asExperiment E
  FractionalClipping.total ((model E).line d p) ((model E).actual (X.first o) (X.second o))/(n:ℚ)

def lineCenter {c n} (E : Construction c n) (d p : Site) (o : E.population.Ω) :=
  let X:=asExperiment E
  (model E).lineReference d p (actualRecord d p (X.first o) (X.second o))

theorem frozen_mse {c n} (E : Construction c n) (w : MomentPaperWindow E) (cmp : physicalComparison E)
    (i : Index (R n)) (p : Site) (pg : p∈grid n) (C : ℚ) (pos : 0≤C)
    (cap : ∀F, feasibleLine n (direction (R n) i) p F → (model E).lineReference (direction (R n) i) p F≤C) :
    let X:=asExperiment E; let d:=direction (R n) i
    FractionalClipping.total X.atoms.toList (fun o=>X.law.mass o*(lineObs E d p o-lineCenter E d p o)^2)≤
      4*(1+C)^2*tolerance E:=by
  intro X d
  let m:=model E
  let L:=line n (point d) (point p)
  let V:=Option L×Option L
  let permitted (v : V):=∀u,v.1=some u→v.2≠some u
  let T:=Finset.univ.filter permitted
  let O (o : E.population.Ω) : V := observed E (point d) (point p) o
  let D (v : V):=m.lineReference d p (siteRecord v)
  let Z:=lineObs E d p
  let scale (v : V):=(1/(n:ℚ))^recordSize (siteRecord v)
  let err:=tolerance E
  let A (o : E.population.Ω) (v : V) : ℚ:=X.law.mass o*(if O o=v then (Z o-D v)^2 else 0)
  have hd : d∈m.dirs:=List.get_mem ..
  have hp : p∈m.grid:=Finset.mem_toList.mpr pg
  have en : 0≤err:=by dsimp [err,tolerance];exact div_nonneg zero_le_one (pow_nonneg (by linarith only [E.width]) _)
  have dec (o) : siteRecord (O o)=actualRecord d p (X.first o) (X.second o):=line_decode E i p o
  have lim (v) (hv : v∈T) : (∑o∈X.atoms,A o v)≤scale v*((1+C)^2*err):=by
    let F:=siteRecord v
    have ok : feasibleLine n d p F:=table_feasibility d p v (Finset.mem_filter.mp hv).2
    have dn : 0≤D v:=line_load_nonnegative E w d p F
    have maxD : D v≤C:=cap F ok
    have q:=Model.line_mse_of_comparison m X.atoms.toList X.law.mass X.first X.second err (feasibleLine n) cmp hd hp ok dn
    dsimp only at q
    have eq1 : (∑o∈X.atoms,A o v)=FractionalClipping.total X.atoms.toList (fun o=>X.law.mass o*
        (if actualRecord d p (X.first o) (X.second o)=F then (Z o-D v)^2 else 0)):=by
      rw [total_atoms];apply Finset.sum_congr rfl;intro o _
      simp only [A,F,←dec,site_record_injective.eq_iff]
    rw [eq1]
    apply q.trans
    have factor : 1+2*D v+(D v)^2≤(1+C)^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr maxD) (show 0≤2+C+D v by linarith only [dn,pos])]
    have sc : 0≤scale v:=by dsimp only [scale];positivity
    change (1+2*D v+(D v)^2)*((1/(n:ℚ))^(recordMarks F).length*err)≤_
    rw [mark_scale]
    have eq : 1/(n:ℚ)^recordSize F=scale v:=by simp only [scale,F,one_div,inv_pow]
    rw [eq]
    exact (mul_le_mul_of_nonneg_right factor (mul_nonneg sc en)).trans_eq (by ring)
  have nn (v : V) : 0≤scale v:=by dsimp only [scale];positivity
  have hd' : point d∈dirs (R n):=List.mem_map.mpr ⟨_,hd,rfl⟩
  have len : L.card≤n:=(List.toFinset_card_le _).trans (line_choice_count (point p) (point d) (dirs_nonzero _ hd'))
  have budget : (∑v∈T,scale v)≤4:=(Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _=>nn v)).trans (record_scales L E.positive len)
  have splitObs (o) : X.law.mass o*(Z o-lineCenter E d p o)^2=∑v∈T,A o v:=by
    have mem : O o∈T:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,observed_distinct E i p o⟩
    have single : (∑v∈T,A o v)=A o (O o):=Finset.sum_eq_single _ (fun b _ neq=>by simp [A,Ne.symm neq]) (fun absent=>False.elim (absent mem))
    rw [single]
    simp only [A,if_true]
    rw [show D (O o)=lineCenter E d p o by unfold D lineCenter;rw [dec]]
  rw [total_atoms]
  change (∑o∈X.atoms,X.law.mass o*(Z o-lineCenter E d p o)^2)≤_
  simp_rw [splitObs]
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum lim).trans
  rw [←Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right budget (mul_nonneg (sq_nonneg _) en)).trans_eq (by ring)

end
end NoFourCircle.ThirdLayer.MergedRootLines
