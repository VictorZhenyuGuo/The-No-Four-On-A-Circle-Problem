import NoFourOnACircleV3_3_HostThirdResourceExcess
import NoFourOnACircleV3_3_HostThirdGraphLoads
import NoFourOnACircleV3_2_ObservedExcess

/-! # The expected excess of every public address in the actual host graph -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.FixedOrder ThirdLayer.PopulationTransfer ThirdLayer.HostMergedRootLines
open ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots FirstSource FirstDirections FirstLineGraph SecondGraph
open RootTestGeometry RootTestVariance PaperScale JointPattern.Grid FractionalClipping ThirdGraph
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def oldAt {c n host} (E : HostPopulation.Construction c n host) (o : E.population.Ω) :=
  historyOld (n:=n) (HostTransfer.first E o) (HostTransfer.second E o)

def lossAt {c n host} (E : HostPopulation.Construction c n host) (o : E.population.Ω) (v : Resource n (R n)) : ℚ :=
  if h : v∈pool (oldAt E o) then
    excess ((HostTransfer.modelData E).graphDegree (HostTransfer.first E o) (HostTransfer.second E o)
      (vertexCode (oldAt E o) ⟨v,h⟩)) ((n:ℚ)*capAt v)
  else 0

theorem loss_nonneg {c n host} (E : HostPopulation.Construction c n host) (o : E.population.Ω) (v) : 0≤lossAt E o v := by
  unfold lossAt
  split
  · exact le_max_right ..
  · rfl

structure LoadCaps (D : Data) (δ : ℚ) : Prop where
  line (i : Dir (R D.n)) (p : FirstLineGraph.Site D.n) (F : LineRecords.Record ThirdLayer.Site) :
    feasibleHostLine D (direction (R D.n) i) (coordinates p) F →
      D.lineReference (direction (R D.n) i) (coordinates p) F≤min 2 (coeff (R D.n) (slot 0 i)+δ)
  axis (i : Dir (R D.n)) (s : ℤ) :
      D.axisReference (direction (R D.n) i) (axisOfLabel i s)≤min 2 (coeff (R D.n) (slot 1 i)+δ)

theorem load_caps (D : Data) (w : LoadWindow D) : LoadCaps D (4/(D.n:ℚ)) := by
  have np : (0:ℚ)<D.n:=Nat.cast_pos.mpr w.positive
  have unit : 4/(D.n:ℚ)≤1 := (div_le_one np).mpr (by exact_mod_cast (show 4≤D.n by have h:=w.large;omega))
  have bound (v:ℚ) : min 1 v+4/(D.n:ℚ)≤2 := by linarith only [min_le_left (1:ℚ) v,unit]
  constructor
  · intro i p F feasible
    have h:=line_capacity D w (direction (R D.n) i) (coordinates p) (List.get_mem ..) F feasible.1
    have h' : D.lineReference (direction (R D.n) i) (coordinates p) F≤min 1 (4/(height (direction (R D.n) i):ℚ))+4/(D.n:ℚ) := by
      have d : 2/(D.n:ℚ)≤4/(D.n:ℚ) := div_le_div_of_nonneg_right (by norm_num) np.le
      linarith only [h,d]
    apply le_min (h'.trans (bound _))
    simpa only [coeff,slot,Equiv.symm_apply_apply,if_pos rfl] using h'
  · intro i s
    have h:=axis_capacity D w i s
    apply le_min (h.trans (bound _))
    simpa only [coeff,slot,Equiv.symm_apply_apply,Fin.isValue,Fin.reduceEq,if_false] using h

private theorem total_mul {X : Type} (xs : List X) (a : ℚ) (f : X→ℚ) : total xs (fun x=>a*f x)=a*total xs f := by
  induction xs with
  | nil=>simp [total]
  | cons x xs ih=>simp only [total,List.map_cons,List.sum_cons] at ih ⊢;rw [ih];ring

theorem actual_line_obs {c n host} (E : HostPopulation.Construction c n host) (d p : ThirdLayer.Site) (o : E.population.Ω) :
    actualLineObs E d p o=total ((HostTransfer.modelData E).model.line d p)
      ((HostTransfer.modelData E).actual (HostTransfer.first E o) (HostTransfer.second E o))/(n:ℚ) := by
  change _=total ((HostTransfer.modelData E).model.line d p)
    (fun x=>(HostTransfer.modelData E).actual (HostTransfer.first E o) (HostTransfer.second E o) x)/(n:ℚ)
  simp_rw [actual_scaled]
  rw [total_mul]
  unfold actualLineObs lineObs
  ring

theorem actual_axis_obs {c n host} (E : HostPopulation.Construction c n host) (a : Axis) (o : E.population.Ω) :
    actualAxisObs E a o=axisLoad (HostTransfer.modelData E).model.heavy (HostTransfer.first E o)
      (HostTransfer.second E o) (HostTransfer.modelData E).sites
      ((HostTransfer.modelData E).raw (HostTransfer.first E o) (HostTransfer.second E o)) a/(n:ℚ) := by
  let D:=HostTransfer.modelData E
  have term (p : ThirdLayer.Site) :
      (if requiresAxis D.model.heavy (HostTransfer.first E o++HostTransfer.second E o) p a then
        D.actual (HostTransfer.first E o) (HostTransfer.second E o) p else 0)=
      2*D.prefactor*(if requiresAxis D.model.heavy (HostTransfer.first E o++HostTransfer.second E o) p a then
        D.model.actual (HostTransfer.first E o) (HostTransfer.second E o) p else 0) := by
    split <;> simp [actual_scaled]
  change _=total D.sites (fun p=>if requiresAxis D.model.heavy (HostTransfer.first E o++HostTransfer.second E o) p a then
    D.actual (HostTransfer.first E o) (HostTransfer.second E o) p else 0)/(n:ℚ)
  simp_rw [term]
  rw [total_mul]
  unfold actualAxisObs axisObs axisLoad
  dsimp only [D,Model.actual]
  ring

theorem line_degree_zero (D : Data) (S T : List ThirdLayer.Site) (i : Dir (R D.n)) (s : ℤ)
    (no : ∀p : FirstLineGraph.Site D.n,coordinates p∈D.sites→¬lineSitesFor i s p)
    (v : (physicalGraph (n:=D.n) S T).Vertex)
    (addr : ((vertexCode (historyOld S T)).symm v).val=.line i s) : D.graphDegree S T v=0 := by
  unfold Data.graphDegree degree total
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hz
  by_cases hit : v∈(physicalGraph (n:=D.n) S T).verticesOf p
  · have touch:=(ThirdGraph.incident _ v p).mp hit
    rw [addr] at touch
    exact False.elim (no p (graph_base_host D S T p hp) ((touches_line _ p i s).mp touch))
  · simp [ThirdClipping.inc,hit]

theorem public_loss {c n host} (E : HostPopulation.Construction c n host)
    (w : LoadWindow (HostTransfer.modelData E)) (cmp : physicalComparison E)
    (δ : ℚ) (ep : 0≤δ) (caps : LoadCaps (HostTransfer.modelData E) δ)
    (v : Resource n (R n)) (pub : isPublic v=true) :
    (∑o∈HostTransfer.atoms E,E.population.mass o*lossAt E o v)≤(n:ℚ)*(δ+rootError E) := by
  let D:=HostTransfer.modelData E
  have pos : 0≤(n:ℚ)*(δ+rootError E):=mul_nonneg (Nat.cast_nonneg _) (add_nonneg ep (root_error_scale E).1.le)
  have none (z : Resource n (R n)) (miss : ∀o,z∉pool (oldAt E o)) :
       (∑o∈HostTransfer.atoms E,E.population.mass o*lossAt E o z)≤(n:ℚ)*(δ+rootError E) := by
    simpa only [lossAt,dif_neg (miss _),mul_zero,Finset.sum_const_zero] using pos
  cases v with
  | privateAxis i t p=>contradiction
  | line i s=>
    by_cases ex : ∃p : FirstLineGraph.Site n,coordinates p∈D.sites ∧ lineSitesFor i s p
    · obtain ⟨p,ph,hp⟩:=ex
      change FirstLineGraph.intercept (direction (R n) i) p=s at hp
      subst s
      let d:=direction (R n) i
      let x:=coordinates p
      let θ:=coeff (R n) (slot 0 i)
      let Z (o : E.population.Ω):=total (D.model.line d x) (D.actual (HostTransfer.first E o) (HostTransfer.second E o))
      have mono (o) : lossAt E o (.line i (FirstLineGraph.intercept d p))≤excess (Z o) ((n:ℚ)*θ) := by
        unfold lossAt
        split
        · exact le_of_eq (congrArg (fun z=>excess z ((n:ℚ)*θ)) (line_degree D _ _ _ i p
            (congrArg Subtype.val ((vertexCode (oldAt E o)).symm_apply_apply _))))
        · exact le_max_right ..
      apply (Finset.sum_le_sum (fun o _=>mul_le_mul_of_nonneg_left (mono o) (E.population.nonneg o))).trans
      refine (ThirdLayer.MergedRootLines.total_excess_rescale (HostTransfer.atoms E) E.population.mass Z n E.positive θ).le.trans ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      simpa only [actual_line_obs] using line_excess E w cmp i x ph θ δ ep (caps.line i p)
    · have zero o : lossAt E o (.line i s)=0 := by
        unfold lossAt
        split
        · rw [line_degree_zero D _ _ i s (by simpa only [not_exists,not_and] using ex) _
            (congrArg Subtype.val ((vertexCode (oldAt E o)).symm_apply_apply _))]
          apply max_eq_right
          have cap : 0≤(n:ℚ)*capAt (Resource.line (n:=n) i s) := by
            apply mul_nonneg (Nat.cast_nonneg _)
            simp only [capAt,role,coeff,slot,Equiv.symm_apply_apply]
            positivity
          exact sub_nonpos.mpr cap
        · rfl
      simpa only [zero,mul_zero,Finset.sum_const_zero] using pos
  | axis i s=>
    by_cases ex : ∃p u : FirstLineGraph.Site n,axisSitesFor i s p u
    · obtain ⟨p,u,hu⟩:=ex
      let a:=axisOfLabel i s
      let θ:=coeff (R n) (slot 1 i)
      let Z (o : E.population.Ω):=axisLoad D.model.heavy (HostTransfer.first E o) (HostTransfer.second E o) D.sites
        (D.raw (HostTransfer.first E o) (HostTransfer.second E o)) a
      have mono (o) : lossAt E o (.axis i s)≤excess (Z o) ((n:ℚ)*θ) := by
        unfold lossAt
        split
        · have hist:=HostTransfer.physical_history E D.model rfl o
          exact le_of_eq (congrArg (fun z=>excess z ((n:ℚ)*θ)) (axis_degree D _ _ hist _ i s
            (congrArg Subtype.val ((vertexCode (oldAt E o)).symm_apply_apply _))))
        · exact le_max_right ..
      apply (Finset.sum_le_sum (fun o _=>mul_le_mul_of_nonneg_left (mono o) (E.population.nonneg o))).trans
      refine (ThirdLayer.MergedRootLines.total_excess_rescale (HostTransfer.atoms E) E.population.mass Z n E.positive θ).le.trans ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      have heq:=axis_from_sites i s p u hu
      have vb:=caps.axis i s
      rw [←heq] at vb
      have q:=axis_excess E w cmp i (coordinates p) (coordinates u)
        (fun h=>hu.1 (coordinates_injective n h)) ((alignment ..).mpr hu.2.1) θ δ ep vb
      dsimp only at q
      rw [heq] at q
      simpa only [actual_axis_obs] using q
    · exact none _ (fun _ h=>ex (axis_witness _ i s h))

end
end NoFourCircle.HostThird
