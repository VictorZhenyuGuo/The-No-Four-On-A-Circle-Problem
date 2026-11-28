import NoFourOnACircleV3_2_SingleIntegrals
/-! # Identifying the integrated first moments with the paper's degree functions -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer BandwidthImplementation
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def pointFamily (p : ThirdLayer.Site) : RootFamily Unit := ⟨{()},fun _=>p,fun _=>.free⟩

def frozenFamily (n : ℕ) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) : RootFamily ThirdLayer.Site :=
  ⟨(grid n).filter (fun y=>aligned b x y=true),id,fun _=>.record x F⟩

def partnerFamily (n : ℕ) (heavy : ThirdLayer.Site→ThirdLayer.Site→Bool) (a : Axis) : RootFamily Chord :=
  ⟨reflectedPairs (grid n) heavy a,Prod.fst,fun e=>.old e.2⟩

def givenIntegral {ι : Type*} {c n} (E : Construction c n) (b : Direction) (k : ℕ) (r : RootFamily ι) (N : ℝ) (next : Bool) :=
  averageFamily r N (fun p v=>singlePinned E p b v k next)

def formalIntegral {ι : Type*} {c n} (E : Construction c n) (b : Direction) (k : ℕ) (r : RootFamily ι) (N : ℝ) (next : Bool) :=
  averageFamily r N (fun p v=>(singleIndependent E p b v k next:ℝ))

def pointMoment {c n} (E : Construction c n) (p : ThirdLayer.Site) :=
  let X:=asExperiment E
  ∑o∈X.atoms,X.law.mass o*(model E).actual (X.first o) (X.second o) p

def lineFirstMoment {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :=
  let X:=asExperiment E
  let m:=model E
  ∑o∈X.atoms,X.law.mass o*(if actualRecord b x (X.first o) (X.second o)=F then
    FractionalClipping.total (m.line b x) (m.actual (X.first o) (X.second o))/(n:ℚ) else 0)

def axisFirstMoment {c n} (E : Construction c n) (a : Axis) :=
  let X:=asExperiment E
  let m:=model E
  ∑o∈X.atoms,X.law.mass o*(axisLoad m.heavy (X.first o) (X.second o) m.grid (m.raw (X.first o) (X.second o)) a/(n:ℚ))

private theorem cast_average {ι : Type*} (r : RootFamily ι) (n : ℕ) (f : ThirdLayer.Site→RootCondition→ℚ) :
    averageFamily r (n:ℝ) (fun p v=>(f p v:ℝ))=(((∑i∈r.roots,f (r.site i) (r.condition i))/(n:ℚ):ℚ):ℝ) := by
  unfold averageFamily;rw [Rat.cast_div,Rat.cast_sum,Rat.cast_natCast]

private theorem lineTotal {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (f : ThirdLayer.Site→ℚ) :
    FractionalClipping.total ((model E).line b x) f=∑p∈(grid n).filter (fun y=>aligned b x y=true),f p := by
  let L:=(model E).line b x
  have eqA : L.toFinset=(grid n).filter (fun y=>aligned b x y=true) := by ext z;simp [L,Model.line,model]
  have nd : L.Nodup:=(grid n).nodup_toList.filter _
  rw [←eqA,FractionalClipping.total,←List.sum_toFinset _ nd]

theorem line_actual_readout {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    averageFamily (frozenFamily n b x F) (n:ℝ) (fun p v=>(singleMoment E p b v:ℝ))=(lineFirstMoment E b x F:ℝ) := by
  rw [cast_average]
  apply congrArg (fun q : ℚ=>(q:ℝ))
  let X:=asExperiment E
  let m:=model E
  let A:=(grid n).filter (fun y=>aligned b x y=true)
  let h o:=actualRecord b x (X.first o) (X.second o)=F
  let w o:=m.actual (X.first o) (X.second o)
  change (∑p∈A,∑o∈X.atoms,X.law.mass o*(if RootCondition.event (.record x F) b (X.first o) (X.second o) then w o p else 0))/(n:ℚ)=_
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  change (∑p∈A,X.law.mass j*(if RootCondition.event (.record x F) b (X.first j) (X.second j) then w j p else 0))/(n:ℚ)=
    X.law.mass j*(if h j then FractionalClipping.total (m.line b x) (w j)/(n:ℚ) else 0)
  have eq : RootCondition.event (.record x F) b (X.first j) (X.second j) ↔ h j :=Iff.rfl
  by_cases yes : h j
  · rw [if_pos yes,lineTotal E b x]
    simp only [if_pos (eq.mpr yes),←Finset.mul_sum];ring
  · simp [if_neg (fun t=>yes (eq.mp t)),yes]

theorem line_formal_readout {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    averageFamily (frozenFamily n b x F) (n:ℝ) (fun p v=>(singleRef E p b v:ℝ))=
      (((model E).recordDensity b x F/(n:ℚ)^recordSize F*(model E).lineReference b x F:ℚ):ℝ) := by
  rw [cast_average];apply congrArg (fun q : ℚ=>(q:ℝ))
  let m:=model E
  let A:=(grid n).filter (fun y=>aligned b x y=true)
  change (∑p∈A,m.recordDensity b x F/(n:ℚ)^recordSize F*m.reference p (.fixed b F))/(n:ℚ)=_
  rw [←Finset.mul_sum,Model.lineReference,lineTotal E b x]
  change _=m.recordDensity b x F/(n:ℚ)^recordSize F*((∑p∈A,m.reference p (.fixed b F))/(n:ℚ))
  ring

private theorem gated_old {n} (m : Model) (S T : List ThirdLayer.Site) (a : Axis) (e : Chord) (he : e∈reflectedPairs (grid n) m.heavy a) :
    summand m a S T e=(if (RootCondition.old e.2).event (0,0) S T then m.actual S T e.1 else 0) := by
  have g:=(mem_pairs _ _ _ _).mp he
  have equiv : requiresAxis m.heavy (S++T) e.1 a ↔ e.2∈S++T := by
    constructor
    · rintro ⟨u,hu,_,_,ax⟩;exact (ProbeGraph.opposite_unique (ax.trans g.2.2.2.2.symm)) ▸ hu
    · intro hu;exact ⟨e.2,hu,g.2.2.1.symm,g.2.2.2.1,g.2.2.2.2⟩
  by_cases h : e.2∈S++T
  · simp [summand,if_pos (equiv.mpr h),RootCondition.event,h]
  · simp [summand,if_neg (fun t=>h (equiv.mp t)),RootCondition.event,h]

theorem axis_actual_readout {c n} (E : Construction c n) (b : Direction) (a : Axis) :
    averageFamily (partnerFamily n (model E).heavy a) (n:ℝ) (fun p v=>(singleMoment E p b v:ℝ))=(axisFirstMoment E a:ℝ) := by
  rw [cast_average];apply congrArg (fun q : ℚ=>(q:ℝ))
  let m:=model E
  let X:=asExperiment E
  let A:=reflectedPairs (grid n) m.heavy a
  change (∑e∈A,∑o∈X.atoms,X.law.mass o*(if (RootCondition.old e.2).event b (X.first o) (X.second o) then m.actual (X.first o) (X.second o) e.1 else 0))/(n:ℚ)=_
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro o _
  have h:=physical_history X m rfl E.support o
  have ax:=axis_load_eq m n a (X.first o) (X.second o) (grid n).nodup_toList (Finset.toList_toFinset _)
    (fun z hz=>(List.mem_append.mp hz).elim (h.first z) (h.second z))
  change (∑e∈A, X.law.mass o*(if (RootCondition.old e.2).event b (X.first o) (X.second o) then m.actual (X.first o) (X.second o) e.1 else 0))/(n:ℚ)=
    X.law.mass o*(axisLoad m.heavy (X.first o) (X.second o) m.grid (m.raw (X.first o) (X.second o)) a/(n:ℚ))
  rw [ax,←Finset.mul_sum,mul_div_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro e he;exact (gated_old m _ _ a e he).symm

theorem axis_formal_readout {c n} (E : Construction c n) (b : Direction) (a : Axis) :
    averageFamily (partnerFamily n (aligned b) a) (n:ℝ) (fun p v=>(singleRef E p b v:ℝ))=
      (((1-(model E).occupancy a)*(model E).axisReference b a:ℚ):ℝ) := by
  rw [cast_average];apply congrArg (fun q : ℚ=>(q:ℝ))
  let m:=model E
  let A:=reflectedPairs (grid n) (aligned b) a
  change (∑e∈A,(1-m.occupancy (ProbeGraph.axisOf e.1 e.2))/(n:ℚ)*referenceWeight m b e)/(n:ℚ)=_
  rw [reference_sum m n b a (grid n).nodup_toList (Finset.toList_toFinset _)]
  have point (e) (he : e∈A) : (1-m.occupancy (ProbeGraph.axisOf e.1 e.2))/(n:ℚ)*referenceWeight m b e=
      (1-m.occupancy a)/(n:ℚ)*referenceWeight m b e := by rw [((mem_pairs ..).mp he).2.2.2.2]
  rw [Finset.sum_congr rfl point,←Finset.mul_sum]
  change (_/(n:ℚ)*_)/(n:ℚ)=_*( _/(n:ℚ)^2)
  ring

end
end NoFourCircle.ThirdLayer.SquareReference
