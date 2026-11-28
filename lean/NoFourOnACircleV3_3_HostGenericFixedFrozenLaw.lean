import NoFourOnACircleV3_3_HostGenericFrozenTableLoss
import NoFourOnACircleV3_3_HostGenericFrozenPairIntegral
import NoFourOnACircleV3_3_HostPaperRecordEncoding
import NoFourOnACircleV3_3_HostSelectorSlices

/-! # Shared-line fixed-order joint law for the original frozen record on the board -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000

theorem fixed_frozen_law {c n host} (E : HostPopulation.Construction c n host) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (law : HostPopulation.PatternLaw E) (k₀ : ℕ) (window : Window E)
    (dim0 : 68+4*k₀≤R n) (i : Index (R n)) (base p q : Site) (pg : p∈grid n) (qg : q∈grid n) (ph : point p∈host) (qh : point q∈host)
    (pOn : aligned (direction (R n) i) base p=true) (on : aligned (direction (R n) i) p q=true)
    (F : LineRecords.Record Site) (support : supportedRecord ((grid n).filter (fun x=>aligned (direction (R n) i) base x=true)) F)
    (allowed : ∀z∈frozenMarks F,point z∈host) (valid : distinctRecord F) (reg : ¬TwoLineRoots.bad (frozenMarks F) p q)
    (T : List (Selector (R n))) (sub : T.Sublist (oneSelectors p (direction (R n) i) (List.finRange (inventory (R n)).length)++
      oneSelectors q (direction (R n) i) (List.finRange (inventory (R n)).length))) (ord : T.length≤k₀) :
    let b:=direction (R n) i;let m:=(HostTransfer.modelData E).model;let S:=MergedRootLines.selectionCount (k₀) (SecondGeometry.directions (R n)).card
    S*((|fixedMean E (frozenBase n b p F (freeKept m n p b) (freeKept m n q b)) T-
      m.recordDensity b base F/(n:ℚ)^recordSize F*retainedReference m p (.fixed b F) b*
        retainedReference m q (.fixed b F) b*positiveProduct E T|:ℚ):ℝ)≤3*sourceError n E.H k₀/(n:ℝ)^recordSize F:=by
  intro b m S
  let keep:=keepForced b;let D:=indexes (R n) keep;let U:=(sides p keep keep T).1;let V:=(sides p keep keep T).2
  have ne : p≠q:=fun eq=>reg (Or.inl eq)
  have roots:=(frozen_original p q ne i on T sub).2.1
  obtain ⟨pi,qi,phys⟩:=frozen_pair_integral E lw law k₀ window dim0 p q pg qg ph qh i on T ord roots
  obtain ⟨v,eq,dis,sup⟩:=encode_record i pi base pOn F support allowed valid
  subst F
  let k : Slots p q U V:=⟨key p i,pi⟩
  let Y:=Finset.univ.filter (fun F : Table n host p q U V=>F k=v)
  let w (F : Table n host p q U V):=candidateFactor (candidateHook p pg ph i pi) m F*lineResponse m F p D*
      (candidateFactor (candidateHook q qg qh i qi) m F*lineResponse m F q D)
  let middle:=∑F∈Y,w F*(tableLaw E F*signedLeaves F (HostMergedRootLines.modelVacancies E) T (tableAxes F p D++tableAxes F q D))
  have ds : D.length≤5:=kept_index_count _ _
  have sz:=domain_size p q keep keep T
  change Fintype.card (Slots p q U V)≤D.length+D.length+T.length at sz
  obtain ⟨left,right,mem⟩:=side_keys p q keep keep T roots
  have dirBase:= (intercept_iff ..).mp ((intercept_iff ..).mpr pOn).symm
  have cap : 2*Fintype.card (Slots p q U V)≤68+4*k₀:=by omega
  have form:=frozen_complete_tables (U:=U) (V:=V) E lw k₀ window dim0 i pi qi v base ne on dirBase pg qg ph qh dis reg T sub left right mem cap ord
  let delta:=sourceError n E.H k₀/(n:ℝ)^recordSize (siteRecord v)
  let ref:=m.recordDensity b base (siteRecord v)/(n:ℚ)^recordSize (siteRecord v)*retainedReference m p (.fixed b (siteRecord v)) b*
    retainedReference m q (.fixed b (siteRecord v)) b*positiveProduct E T
  let actual:=fixedMean E (frozenBase n b p (siteRecord v) (freeKept m n p b) (freeKept m n q b)) T
  have a : S*((|actual-middle|:ℚ):ℝ)≤delta:=phys v dis reg sup
  have f : S*((|middle-ref|:ℚ):ℝ)≤2*delta:=by
    apply form.trans_eq;dsimp only [delta];ring
  have pos (k d : ℕ) : 0≤MergedRootLines.selectionCount k d:=by unfold MergedRootLines.selectionCount;positivity
  have S0 : 0≤S:=pos ..
  exact (weighted_moment_triangle S S0 _ middle _ delta a f).trans_eq (by dsimp only [delta];ring)

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
