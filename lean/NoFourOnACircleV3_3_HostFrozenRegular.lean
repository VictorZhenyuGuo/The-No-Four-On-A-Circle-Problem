import NoFourOnACircleV3_3_HostRecordDensityCap
import NoFourOnACircleV3_3_HostAxisOmissions
import NoFourOnACircleV3_2_FrozenMomentWindow

/-! # Actual host frozen-line moments and exact root-pair decompositions -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer BandwidthImplementation SquareReference
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def frozenSites {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : Site) : Finset Site :=
  ((HostTransfer.modelData E).model.line b x).toFinset

theorem mem_frozenSites {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x p : Site) :
    p∈frozenSites E b x ↔ p∈(HostTransfer.modelData E).sites ∧ aligned b x p=true := by
  simp only [frozenSites,List.mem_toFinset,Model.line,List.mem_filter]
  rfl

theorem frozenSites_size {c n host} (E : HostPopulation.Construction c n host) (b : Direction)
    (hb : b∈(HostTransfer.modelData E).model.dirs) (x : Site) : (frozenSites E b x).card≤n :=
  (List.toFinset_card_le _).trans (HostThird.model_line_length (HostTransfer.modelData E) b x
    (HostThird.model_direction_nonzero _ b hb))

def frozenActualLoss {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :=
  let m:=(HostTransfer.modelData E).model
  let L:=frozenSites E b x
  let M:=frozenMarks F
  |∑p∈L,∑q∈L.filter (TwoLineRoots.bad M p),∑o∈HostTransfer.atoms E,if actualRecord b x (HostTransfer.first E o) (HostTransfer.second E o)=F then
      E.population.mass o*m.actual (HostTransfer.first E o) (HostTransfer.second E o) p*m.actual (HostTransfer.first E o) (HostTransfer.second E o) q else 0|/(n:ℚ)^2

def frozenFormalLoss {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :=
  let m:=(HostTransfer.modelData E).model
  let L:=frozenSites E b x
  let M:=frozenMarks F
  |∑p∈L,∑q∈L.filter (TwoLineRoots.bad M p),
      m.recordDensity b x F*m.reference p (.fixed b F)*m.reference q (.fixed b F)/(n:ℚ)^recordSize F|/(n:ℚ)^2

def frozenMoment {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :=
  let m:=(HostTransfer.modelData E).model
  ∑j∈HostTransfer.atoms E,E.population.mass j*(if actualRecord b x (HostTransfer.first E j) (HostTransfer.second E j)=F then
      (FractionalClipping.total (m.line b x) (m.actual (HostTransfer.first E j) (HostTransfer.second E j))/(n:ℚ))^2 else 0)

def frozenPrediction {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :=
  let m:=(HostTransfer.modelData E).model
  m.recordDensity b x F/(n:ℚ)^recordSize F*(m.lineReference b x F)^2

def rootTerm {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) (p q : ThirdLayer.Site) :=
  let m:=(HostTransfer.modelData E).model
  ∑o∈HostTransfer.atoms E,if actualRecord b x (HostTransfer.first E o) (HostTransfer.second E o)=F then
      E.population.mass o*m.actual (HostTransfer.first E o) (HostTransfer.second E o) p*m.actual (HostTransfer.first E o) (HostTransfer.second E o) q else 0

def formalRootTerm {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) (p q : ThirdLayer.Site) :=
  let m:=(HostTransfer.modelData E).model
  m.recordDensity b x F*m.reference p (.fixed b F)*m.reference q (.fixed b F)/(n:ℚ)^recordSize F

def regularLine {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) (t : ThirdLayer.Site→ThirdLayer.Site→ℚ) :=
  let L:=frozenSites E b x
  (∑p∈L,∑q∈L.filter (fun q=>¬TwoLineRoots.bad (frozenMarks F) p q),t p q)/(n:ℚ)^2

private theorem split_line (n : ℕ) (L M : Finset ThirdLayer.Site) (t : ThirdLayer.Site→ThirdLayer.Site→ℚ) :
    (∑p∈L,∑q∈L,t p q)/(n:ℚ)^2-(∑p∈L,∑q∈L.filter (fun q=>¬TwoLineRoots.bad M p q),t p q)/(n:ℚ)^2=
    (∑p∈L,∑q∈L.filter (TwoLineRoots.bad M p),t p q)/(n:ℚ)^2 := by
  rw [←sub_div,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  have h:=Finset.sum_filter_add_sum_filter_not L (TwoLineRoots.bad M p) (t p)
  linarith only [h]

theorem frozen_physical_regular {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    |frozenMoment E b x F-regularLine E b x F (rootTerm E b x F)|=frozenActualLoss E b x F := by
  let m:=(HostTransfer.modelData E).model
  let L:=frozenSites E b x
  let M:=frozenMarks F
  let w j:=m.actual (HostTransfer.first E j) (HostTransfer.second E j)
  let h j:=actualRecord b x (HostTransfer.first E j) (HostTransfer.second E j)=F
  have eqA : (m.line b x).toFinset=L := rfl
  have phy:=physical_line (HostTransfer.atoms E) E.population.mass h w (m.line b x) (HostThird.model_line_nodup (HostTransfer.modelData E) b x) L eqA n
  have term (p q : ThirdLayer.Site) :
      (∑o∈HostTransfer.atoms E,E.population.mass o*(if h o then w o p*w o q else 0))=rootTerm E b x F p q := by
    apply Finset.sum_congr rfl
    intro o _
    change E.population.mass o*(if h o then w o p*w o q else 0)=if h o then E.population.mass o*w o p*w o q else 0
    split <;> ring
  simp_rw [term] at phy
  change frozenMoment E b x F=_ at phy
  rw [phy]
  change |(∑p∈L,∑q∈L,rootTerm E b x F p q)/(n:ℚ)^2-(∑p∈L,∑q∈L.filter (fun q=>¬TwoLineRoots.bad M p q),rootTerm E b x F p q)/(n:ℚ)^2|=_
  rw [split_line,abs_div,abs_of_nonneg (sq_nonneg (n:ℚ))]
  rfl

theorem frozen_prediction_total {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    let L:=frozenSites E b x
    frozenPrediction E b x F=(∑p∈L,∑q∈L,formalRootTerm E b x F p q)/(n:ℚ)^2 := by
  intro L
  let m:=(HostTransfer.modelData E).model
  let f z:=m.reference z (.fixed b F)
  have eqA : (m.line b x).toFinset=L := rfl
  have nd : (m.line b x).Nodup:=HostThird.model_line_nodup (HostTransfer.modelData E) b x
  have tr : FractionalClipping.total (m.line b x) f=∑p∈L,f p :=
    by rw [FractionalClipping.total,←eqA,←List.sum_toFinset _ nd]
  have num : frozenPrediction E b x F=(∑p∈L,∑q∈L,formalRootTerm E b x F p q)/(n:ℚ)^2 := by
    change m.recordDensity b x F/(n:ℚ)^recordSize F*(FractionalClipping.total (m.line b x) f/(n:ℚ))^2=_
    rw [tr]
    unfold formalRootTerm
    change _=(∑p∈L,∑q∈L,m.recordDensity b x F*f p*f q/(n:ℚ)^recordSize F)/(n:ℚ)^2
    simp_rw [←Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul]
    rw [←Finset.mul_sum]
    ring
  exact num

theorem frozen_reference_regular {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    |frozenPrediction E b x F-regularLine E b x F (formalRootTerm E b x F)|=frozenFormalLoss E b x F := by
  let m:=(HostTransfer.modelData E).model
  let L:=frozenSites E b x
  let M:=frozenMarks F
  have num:=frozen_prediction_total E b x F
  rw [num]
  change |(∑p∈L,∑q∈L,formalRootTerm E b x F p q)/(n:ℚ)^2-(∑p∈L,∑q∈L.filter (fun q=>¬TwoLineRoots.bad M p q),formalRootTerm E b x F p q)/(n:ℚ)^2|=_
  rw [split_line,abs_div,abs_of_nonneg (sq_nonneg (n:ℚ))]
  rfl


end
end NoFourCircle.ThirdLayer.HostMergedRootLines
