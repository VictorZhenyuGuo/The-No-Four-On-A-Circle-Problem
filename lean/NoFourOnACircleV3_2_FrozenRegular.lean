import NoFourOnACircleV3_2_FrozenOmissionWindow
/-! # The physical and reference frozen-line second moments after their root omissions -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer BandwidthImplementation
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def frozenMoment {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :=
  let X:=asExperiment E
  let m:=model E
  ∑j∈X.atoms,X.law.mass j*(if actualRecord b x (X.first j) (X.second j)=F then
      (FractionalClipping.total (m.line b x) (m.actual (X.first j) (X.second j))/(n:ℚ))^2 else 0)

def frozenPrediction {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :=
  let m:=model E
  m.recordDensity b x F/(n:ℚ)^recordSize F*(m.lineReference b x F)^2

def rootTerm {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) (p q : ThirdLayer.Site) :=
  let X:=asExperiment E
  let m:=model E
  ∑o∈X.atoms,if actualRecord b x (X.first o) (X.second o)=F then
      X.law.mass o*m.actual (X.first o) (X.second o) p*m.actual (X.first o) (X.second o) q else 0

def formalRootTerm {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) (p q : ThirdLayer.Site) :=
  let m:=model E
  m.recordDensity b x F*m.reference p (.fixed b F)*m.reference q (.fixed b F)/(n:ℚ)^recordSize F

def regularLine (n : ℕ) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) (t : ThirdLayer.Site→ThirdLayer.Site→ℚ) :=
  let L:=(grid n).filter (fun y=>aligned b x y=true)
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

theorem frozen_physical_regular {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    |frozenMoment E b x F-regularLine n b x F (rootTerm E b x F)|=frozenActualLoss E b x F := by
  let m:=model E
  let X:=asExperiment E
  let L:=(grid n).filter (fun y=>aligned b x y=true)
  let M:=frozenMarks F
  let w j:=m.actual (X.first j) (X.second j)
  let h j:=actualRecord b x (X.first j) (X.second j)=F
  have eqA : (m.line b x).toFinset=L := by ext z;simp [m,Model.line,model,L]
  have phy:=physical_line X.atoms X.law.mass h w (m.line b x) ((grid n).nodup_toList.filter _) L eqA n
  have term (p q : ThirdLayer.Site) :
      (∑o∈X.atoms,X.law.mass o*(if h o then w o p*w o q else 0))=rootTerm E b x F p q := by
    apply Finset.sum_congr rfl
    intro o _
    change X.law.mass o*(if h o then w o p*w o q else 0)=if h o then X.law.mass o*w o p*w o q else 0
    split <;> ring
  simp_rw [term] at phy
  change frozenMoment E b x F=_ at phy
  rw [phy]
  change |(∑p∈L,∑q∈L,rootTerm E b x F p q)/(n:ℚ)^2-(∑p∈L,∑q∈L.filter (fun q=>¬TwoLineRoots.bad M p q),rootTerm E b x F p q)/(n:ℚ)^2|=_
  rw [split_line,abs_div,abs_of_nonneg (sq_nonneg (n:ℚ))]
  rfl

theorem frozen_prediction_total {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    let L:=(grid n).filter (fun y=>aligned b x y=true)
    frozenPrediction E b x F=(∑p∈L,∑q∈L,formalRootTerm E b x F p q)/(n:ℚ)^2 := by
  intro L
  let m:=model E
  let f z:=m.reference z (.fixed b F)
  have eqA : (m.line b x).toFinset=L := by ext z;simp [m,Model.line,model,L]
  have nd : (m.line b x).Nodup:=(grid n).nodup_toList.filter _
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

theorem frozen_reference_regular {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    |frozenPrediction E b x F-regularLine n b x F (formalRootTerm E b x F)|=frozenFormalLoss E b x F := by
  let m:=model E
  let L:=(grid n).filter (fun y=>aligned b x y=true)
  let M:=frozenMarks F
  have num:=frozen_prediction_total E b x F
  rw [num]
  change |(∑p∈L,∑q∈L,formalRootTerm E b x F p q)/(n:ℚ)^2-(∑p∈L,∑q∈L.filter (fun q=>¬TwoLineRoots.bad M p q),formalRootTerm E b x F p q)/(n:ℚ)^2|=_
  rw [split_line,abs_div,abs_of_nonneg (sq_nonneg (n:ℚ))]
  rfl

theorem paper_frozen_regular {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∃E : Construction c n,PatternLaw E ∧ ∀(b : Direction),b∈(model E).dirs→∀(x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site),
    ((|(frozenMoment E b x F-frozenPrediction E b x F)-
      (regularLine n b x F (rootTerm E b x F)-regularLine n b x F (formalRootTerm E b x F))|:ℚ):ℝ)
        ≤(n:ℝ)^(-(9/10):ℝ)/(n:ℝ)^recordSize F := by
  filter_upwards [paper_frozen_omission cp] with n data
  obtain ⟨E,law,pay⟩:=data
  refine ⟨E,law,?_⟩
  intro b hb x F
  let M:=frozenMoment E b x F
  let C:=regularLine n b x F (rootTerm E b x F)
  let P:=frozenPrediction E b x F
  let Q:=regularLine n b x F (formalRootTerm E b x F)
  change (((|(M-P)-(C-Q)|:ℚ):ℝ))≤_
  rw [show (M-P)-(C-Q)=(M-C)-(P-Q) by ring]
  have e:=abs_sub (M-C) (P-Q)
  rw [show |M-C|=frozenActualLoss E b x F from frozen_physical_regular E b x F,
    show |P-Q|=frozenFormalLoss E b x F from frozen_reference_regular E b x F] at e
  exact ((Rat.cast_le (K:=ℝ)).mpr e).trans (pay b hb x F)

end
end NoFourCircle.ThirdLayer.SquareReference
