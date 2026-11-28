import NoFourOnACircleV3_2_SingleReadout
/-! # The point, frozen-line and common-bisector first moments in Lemma 5.1 -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer BandwidthImplementation
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def firstDifferences {ι κ : Type*} {c n} (E : Construction c n) (b : Direction) (k : ℕ) (r : RootFamily ι) (s : RootFamily κ) (N : ℝ) :=
  |givenIntegral E b k r N false-formalIntegral E b k s N false|+
  |givenIntegral E b k r N true-formalIntegral E b k s N true|

def horizontalRoot : Direction := (1,0)

theorem horizontal_root_mem {c n} (E : Construction c n) : horizontalRoot∈(model E).dirs := by
  apply Finset.mem_toList.mpr
  apply Finset.mem_filter.mpr
  exact ⟨(FirstDirections.mem_box _ _).mpr E.window.positiveR,by decide⟩

theorem free_first_discrepancy {c n} (E : Construction c n) (law : PatternLaw E)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    (k : ℕ) (rank : 68+3*k≤R n) (hh : (100:ℝ)≤E.H) (p : ThirdLayer.Site) (hp : p∈grid n) :
    |(pointMoment E p:ℝ)-((model E).reference p .free:ℝ)|≤
    firstDifferences E horizontalRoot k (pointFamily p) (pointFamily p) 1+oneRootError c n k := by
  have z:=root_integral_discrepancy E law α β trial k rank hh horizontalRoot (horizontal_root_mem E)
    (pointFamily p) (pointFamily p) 0 1 1 (by norm_num) (by norm_num)
    (fun _ _=>⟨hp,rfl,trivial⟩) (fun _ _=>⟨hp,rfl⟩) (by simp [pointFamily]) (by simp [pointFamily])
  change |_-_|≤firstDifferences E horizontalRoot k (pointFamily p) (pointFamily p) 1+_/(_)^0*1 at z
  have one : singleMoment E p horizontalRoot .free=pointMoment E p:=by simp [singleMoment,pointMoment,RootCondition.event]
  simpa only [averageFamily,pointFamily,Finset.sum_singleton,div_one,mul_one,pow_zero,one,singleRef,RootCondition.lift] using z

theorem line_first_discrepancy {c n} (E : Construction c n) (law : PatternLaw E)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    (k : ℕ) (rank : 68+3*k≤R n) (hh : (100:ℝ)≤E.H) (b : Direction) (hb : b∈(model E).dirs) (x : ThirdLayer.Site)
    (F : LineRecords.Record ThirdLayer.Site) (ok : supportedRecord ((grid n).filter (fun y=>aligned b x y=true)) F) :
    let r:=frozenFamily n b x F
    |(lineFirstMoment E b x F:ℝ)-(((model E).recordDensity b x F/(n:ℚ)^recordSize F*(model E).lineReference b x F:ℚ):ℝ)|≤
      firstDifferences E b k r r (n:ℝ)+oneRootError c n k/(n:ℝ)^recordSize F := by
  intro r
  have np : (0:ℝ)<n:=by exact_mod_cast E.positive
  have cap : (r.roots.card:ℝ)/(n:ℝ)≤1:=(div_le_one np).mpr (by exact_mod_cast row_length E x b hb)
  have z:=root_integral_discrepancy E law α β trial k rank hh b hb r r (recordSize F) n 1 np zero_le_one
    (fun i hi=>⟨(Finset.mem_filter.mp hi).1,rfl,ok⟩) (fun i hi=>⟨(Finset.mem_filter.mp hi).1,rfl⟩) cap cap
  change |averageFamily r (n:ℝ) (fun p v=>(singleMoment E p b v:ℝ))-averageFamily r (n:ℝ) (fun p v=>(singleRef E p b v:ℝ))|≤
      firstDifferences E b k r r n+_*1 at z
  rw [show r=frozenFamily n b x F from rfl,line_actual_readout,line_formal_readout,mul_one] at z
  exact z

theorem axis_first_discrepancy {c n} (E : Construction c n) (law : PatternLaw E)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    (k : ℕ) (rank : 68+3*k≤R n) (hh : (100:ℝ)≤E.H) (b : Direction) (hb : b∈(model E).dirs) (a : Axis) :
    let r:=partnerFamily n (model E).heavy a
    let s:=partnerFamily n (aligned b) a
    |(axisFirstMoment E a:ℝ)-((((1-(model E).occupancy a)*(model E).axisReference b a):ℚ):ℝ)|≤
      firstDifferences E b k r s n+oneRootError c n k := by
  intro r s
  have np : (0:ℝ)<n:=by exact_mod_cast E.positive
  have cap (h : ThirdLayer.Site→ThirdLayer.Site→Bool) : ((partnerFamily n h a).roots.card:ℝ)/(n:ℝ)≤n:=by
    apply (div_le_iff₀ np).mpr
    rw [←sq]
    exact_mod_cast (pair_count (grid n) h a).trans (grid_card n)
  have z:=root_integral_discrepancy E law α β trial k rank hh b hb r s 1 n n np np.le
    (fun i hi=>⟨((mem_pairs ..).mp hi).1,rfl,trivial⟩) (fun i hi=>⟨((mem_pairs ..).mp hi).1,rfl⟩) (cap _) (cap _)
  change |averageFamily r (n:ℝ) (fun p v=>(singleMoment E p b v:ℝ))-averageFamily s (n:ℝ) (fun p v=>(singleRef E p b v:ℝ))|≤
      firstDifferences E b k r s n+_/((n:ℝ)^1)*n at z
  rw [show r=partnerFamily n (model E).heavy a from rfl,show s=partnerFamily n (aligned b) a from rfl,axis_actual_readout,axis_formal_readout,pow_one,div_mul_cancel₀ _ np.ne'] at z
  exact z

end
end NoFourCircle.ThirdLayer.SquareReference
