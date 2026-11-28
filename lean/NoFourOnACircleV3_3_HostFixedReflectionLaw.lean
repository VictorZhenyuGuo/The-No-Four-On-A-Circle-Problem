import NoFourOnACircleV3_3_HostFullIndependentPair
import NoFourOnACircleV3_3_HostIndependentWindow
import NoFourOnACircleV3_3_HostBothPartnerIntegrals

/-! # The manuscript fixed-order comparison for two genuine reflected roots -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

/-- The full physical observable, with real line records and probes, compares
to the two original partner responses and the independently averaged ordinary
slots. The common vacancy occurs once, and the bound includes the full number
of selector choices through the truncation order. -/
theorem fixed_reflection_law {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (load : HostThird.LoadWindow (HostTransfer.modelData E)) (window : MomentPaperWindow E) (dim0 : 68+4*truncationOrder n≤R n)
    (i : Index (R n)) (z : ℤ) (e f : Chord)
    (eh : e∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (fh : f∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (eHost : point e.1∈host ∧ point e.2∈host) (fHost : point f.1∈host ∧ point f.2∈host)
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) (T : List (Selector (R n)))
    (sub : T.Sublist (allSelectors (R n) e f (direction (R n) i))) (ord : T.length≤truncationOrder n) :
    let b:=direction (R n) i;let keep:=keepForced b;let m:=(HostTransfer.modelData E).model
    let a:=PaperPattern.Rejection.Pools.axis (point b) z
    let S:=MergedRootLines.selectionCount (truncationOrder n) (SecondGeometry.directions (R n)).card
    S*((|(∑o∈HostTransfer.atoms E,E.population.mass o*eval (HostTransfer.first E o) (HostTransfer.second E o)
      (fixedOrder (grid n) m.heavy (times (keptRoot m n e keep) (keptRoot m n f keep)) (T.map MergedRootLines.Selector.test)))-
      (1-m.occupancy a)*(∑x : Bool,partnerPart E e b x)*(∑y : Bool,partnerPart E f b y)*positiveProduct E T|:ℚ):ℝ)≤
        24*(realWidth c n)^(-21:ℝ)/(n:ℝ)^2:=by
  intro b keep m a S
  have roots:=(MergedRootLines.ordinary_subset reg b T sub).2.1
  let U:=(sides e.1 keep keep T).1;let V:=(sides e.1 keep keep T).2
  obtain ⟨h,t,hi,ti,actual⟩:=both_partner_integrals E law load window dim0 i z e f eh fh eHost fHost reg T roots ord
  let g:=Fintype.card (Slots e.1 f.1 U V)
  have rootCount:=domain_size e.1 f.1 keep keep T
  have nn : (indexes (R n) keep).length≤5:=kept_index_count (R n) b
  have rank : 2*g≤68+4*truncationOrder n:=by change g≤(indexes (R n) keep).length+(indexes (R n) keep).length+T.length at rootCount;omega
  have pp : 0<g:=Fintype.card_pos_iff.mpr ⟨h.slot⟩
  have keys:=side_keys e.1 f.1 keep keep T roots
  have saved (j) (inD : j∈indexes (R n) (keepForced (direction (R n) h.i))) : j∈indexes (R n) keep:=by simpa only [hi] using inD
  have comp:=independent_pair_error E load window.first window.second window.trial i z e f eh fh reg h t (ti.trans hi.symm)
    (rank.trans dim0) T (by simpa only [hi] using sub) (fun j w=>keys.1 j (saved j w))
    (fun j w=>keys.2.1 j (saved j w)) keys.2.2
  dsimp only at comp
  have ax : ProbeGraph.axisOf e.1 e.2=a:=((mem_pairs ..).mp eh).2.2.2.2
  rw [hi,ax] at comp
  have S0 : 0≤S:=by dsimp [S,MergedRootLines.selectionCount];positivity
  have formal:=(mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr comp) S0).trans (independent_window E window g T.length rank (by omega) ord)
  let phys:=∑o∈HostTransfer.atoms E,E.population.mass o*eval (HostTransfer.first E o) (HostTransfer.second E o)
    (fixedOrder (grid n) m.heavy (times (keptRoot m n e keep) (keptRoot m n f keep)) (T.map MergedRootLines.Selector.test))
  let tab:=∑F : Table n host e.1 f.1 U V,twoRootCoefficient h t m keep keep F*(tableLaw E F*signedLeaves F (modelVacancies E) T (twoRootAxes e f keep keep F))
  let ref:=(1-m.occupancy a)*(∑x : Bool,partnerPart E e b x)*(∑y : Bool,partnerPart E f b y)*positiveProduct E T
  change S*((|phys-tab|:ℚ):ℝ)≤_ at actual
  change S*((|tab-ref|:ℚ):ℝ)≤_ at formal
  change S*((|phys-ref|:ℚ):ℝ)≤_
  have tri:=(Rat.cast_le (K:=ℝ)).mpr (abs_sub_le phys tab ref)
  push_cast only [Rat.cast_add] at tri
  have bound:=mul_le_mul_of_nonneg_left tri S0
  rw [mul_add] at bound
  exact (bound.trans (add_le_add actual formal)).trans_eq (by ring)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
