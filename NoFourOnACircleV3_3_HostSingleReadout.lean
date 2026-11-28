import NoFourOnACircleV3_3_HostSingleMomentLaw
import NoFourOnACircleV3_3_HostReflectionDomain
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer BandwidthImplementation SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable
def pointMoment {c n host} (E : HostPopulation.Construction c n host) (p : ThirdLayer.Site) :=
  ∑o∈HostTransfer.atoms E,E.population.mass o*(HostTransfer.modelData E).model.actual (HostTransfer.first E o) (HostTransfer.second E o) p

def lineFirstMoment {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :=
  let m:=(HostTransfer.modelData E).model
  ∑o∈HostTransfer.atoms E,E.population.mass o*(if actualRecord b x (HostTransfer.first E o) (HostTransfer.second E o)=F then
    FractionalClipping.total (m.line b x) (m.actual (HostTransfer.first E o) (HostTransfer.second E o))/(n:ℚ) else 0)

def axisFirstMoment {c n host} (E : HostPopulation.Construction c n host) (a : Axis) :=
  let m:=(HostTransfer.modelData E).model
  ∑o∈HostTransfer.atoms E,E.population.mass o*(axisLoad m.heavy (HostTransfer.first E o) (HostTransfer.second E o) m.grid (m.raw (HostTransfer.first E o) (HostTransfer.second E o)) a/(n:ℚ))

private theorem lineTotal {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (f : ThirdLayer.Site→ℚ) :
    FractionalClipping.total ((HostTransfer.modelData E).model.line b x) f=∑p∈(HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned b x y=true),f p := by
  let L:=(HostTransfer.modelData E).model.line b x
  have eqA : L.toFinset=(HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned b x y=true) := by ext z;simp [L,Model.line,HostThird.Data.model]
  have nd : L.Nodup:=(HostThird.sites_nodup _).filter _
  rw [←eqA,FractionalClipping.total,←List.sum_toFinset _ nd]

theorem line_actual_readout {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    (∑p∈(HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned b x y=true),(singleMoment E p b (.record x F):ℝ))/(n:ℝ)=(lineFirstMoment E b x F:ℝ) := by
  rw [←Rat.cast_natCast (α:=ℝ) n,←Rat.cast_sum,←Rat.cast_div]
  apply congrArg (fun q : ℚ=>(q:ℝ))
  let m:=(HostTransfer.modelData E).model
  let A:=(HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned b x y=true)
  let h o:=actualRecord b x (HostTransfer.first E o) (HostTransfer.second E o)=F
  let w o:=m.actual (HostTransfer.first E o) (HostTransfer.second E o)
  change (∑p∈A,∑o∈HostTransfer.atoms E,E.population.mass o*(if RootCondition.event (.record x F) b (HostTransfer.first E o) (HostTransfer.second E o) then w o p else 0))/(n:ℚ)=_
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  change (∑p∈A,E.population.mass j*(if RootCondition.event (.record x F) b (HostTransfer.first E j) (HostTransfer.second E j) then w j p else 0))/(n:ℚ)=
    E.population.mass j*(if h j then FractionalClipping.total (m.line b x) (w j)/(n:ℚ) else 0)
  have eq : RootCondition.event (.record x F) b (HostTransfer.first E j) (HostTransfer.second E j) ↔ h j :=Iff.rfl
  by_cases yes : h j
  · rw [if_pos yes,lineTotal E b x]
    simp only [if_pos (eq.mpr yes),←Finset.mul_sum];ring
  · simp [if_neg (fun t=>yes (eq.mp t)),yes]

theorem line_formal_readout {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    (∑p∈(HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned b x y=true),(singleRef E p b (.record x F):ℝ))/(n:ℝ)=
      (((HostTransfer.modelData E).model.recordDensity b x F/(n:ℚ)^recordSize F*(HostTransfer.modelData E).model.lineReference b x F:ℚ):ℝ) := by
  rw [←Rat.cast_natCast (α:=ℝ) n,←Rat.cast_sum,←Rat.cast_div];apply congrArg (fun q : ℚ=>(q:ℝ))
  let m:=(HostTransfer.modelData E).model
  let A:=(HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned b x y=true)
  change (∑p∈A,m.recordDensity b x F/(n:ℚ)^recordSize F*m.reference p (.fixed b F))/(n:ℚ)=_
  rw [←Finset.mul_sum,Model.lineReference,lineTotal E b x]
  change _=m.recordDensity b x F/(n:ℚ)^recordSize F*((∑p∈A,m.reference p (.fixed b F))/(n:ℚ))
  ring

private theorem gated_old {G : Finset Site} (m : Model) (S T : List ThirdLayer.Site) (a : Axis) (e : Chord) (he : e∈reflectedPairs G m.heavy a) :
    summand m a S T e=(if (RootCondition.old e.2).event (0,0) S T then m.actual S T e.1 else 0) := by
  have g:=(mem_pairs _ _ _ _).mp he
  have equiv : requiresAxis m.heavy (S++T) e.1 a ↔ e.2∈S++T := by
    constructor
    · rintro ⟨u,hu,_,_,ax⟩;exact (ProbeGraph.opposite_unique (ax.trans g.2.2.2.2.symm)) ▸ hu
    · intro hu;exact ⟨e.2,hu,g.2.2.1.symm,g.2.2.2.1,g.2.2.2.2⟩
  by_cases h : e.2∈S++T
  · simp [summand,if_pos (equiv.mpr h),RootCondition.event,h]
  · simp [summand,if_neg (fun t=>h (equiv.mp t)),RootCondition.event,h]

theorem axis_actual_readout {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (a : Axis) :
    (∑e∈reflectedSupport E a,(singleMoment E e.1 b (.old e.2):ℝ))/(n:ℝ)=(axisFirstMoment E a:ℝ) := by
  rw [←Rat.cast_natCast (α:=ℝ) n,←Rat.cast_sum,←Rat.cast_div];apply congrArg (fun q : ℚ=>(q:ℝ))
  let m:=(HostTransfer.modelData E).model
  let A:=reflectedPairs (HostTransfer.modelData E).sites.toFinset m.heavy a
  change (∑e∈A,∑o∈HostTransfer.atoms E,E.population.mass o*(if (RootCondition.old e.2).event b (HostTransfer.first E o) (HostTransfer.second E o) then m.actual (HostTransfer.first E o) (HostTransfer.second E o) e.1 else 0))/(n:ℚ)=_
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro o _
  have ax:=HostTransfer.axis_load_eq m a (HostTransfer.first E o) (HostTransfer.second E o) (HostThird.sites_nodup _) (fun x hx=>List.mem_toFinset.mpr ((List.mem_append.mp hx).elim (HostTransfer.first_in_host E o x) (HostTransfer.second_in_host E o x)))
  change (∑e∈A, E.population.mass o*(if (RootCondition.old e.2).event b (HostTransfer.first E o) (HostTransfer.second E o) then m.actual (HostTransfer.first E o) (HostTransfer.second E o) e.1 else 0))/(n:ℚ)=
    E.population.mass o*(axisLoad m.heavy (HostTransfer.first E o) (HostTransfer.second E o) m.grid (m.raw (HostTransfer.first E o) (HostTransfer.second E o)) a/(n:ℚ))
  rw [ax,←Finset.mul_sum,mul_div_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro e he;exact (gated_old m _ _ a e he).symm

theorem axis_formal_readout {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (a : Axis) :
    (∑e∈reflectedPairs (HostTransfer.modelData E).sites.toFinset (aligned b) a,(singleRef E e.1 b (.old e.2):ℝ))/(n:ℝ)=
      (((1-(HostTransfer.modelData E).model.occupancy a)*(HostTransfer.modelData E).model.axisReference b a:ℚ):ℝ) := by
  rw [←Rat.cast_natCast (α:=ℝ) n,←Rat.cast_sum,←Rat.cast_div];apply congrArg (fun q : ℚ=>(q:ℝ))
  let m:=(HostTransfer.modelData E).model
  let A:=reflectedPairs (HostTransfer.modelData E).sites.toFinset (aligned b) a
  change (∑e∈A,(1-m.occupancy (ProbeGraph.axisOf e.1 e.2))/(n:ℚ)*referenceWeight m b e)/(n:ℚ)=_
  rw [HostPairLoss.reference_sum m b a (HostThird.sites_nodup _)]
  have point (e) (he : e∈A) : (1-m.occupancy (ProbeGraph.axisOf e.1 e.2))/(n:ℚ)*referenceWeight m b e=
      (1-m.occupancy a)/(n:ℚ)*referenceWeight m b e := by rw [((mem_pairs ..).mp he).2.2.2.2]
  rw [Finset.sum_congr rfl point,←Finset.mul_sum]
  change ((1-m.occupancy a)/(n:ℚ)*(∑e∈A,referenceWeight m b e))/(n:ℚ)=(1-m.occupancy a)*((∑e∈A,referenceWeight m b e)/(n:ℚ)^2)
  ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
