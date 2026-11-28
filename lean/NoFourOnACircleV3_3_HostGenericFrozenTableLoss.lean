import NoFourOnACircleV3_3_HostFrozenTableLoss
import NoFourOnACircleV3_3_HostGenericOtherTableWeights
import NoFourOnACircleV3_3_HostUnforcedRead
import NoFourOnACircleV3_3_HostFrozenTrialReadout
import NoFourOnACircleV3_3_HostFrozenCleanReads
import NoFourOnACircleV3_3_HostFrozenPaperReference

/-! # Integrating every independent frozen double-root table, including both diagonal losses -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000
set_option exponentiation.threshold 12000

theorem frozen_complete_tables {c n host p q} {U V : Finset (Index (R n))} (E : HostPopulation.Construction c n host)
    (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (k₀ : ℕ) (window : Window E) (dim0 : 68+4*k₀≤R n)
    (i : Index (R n)) (pi : key p i∈merged p q U V) (qi : key q i∈merged p q U V)
    (v : Option (carrier n host p q U (key p i))×Option (carrier n host p q U (key p i))) (base : Site)
    (ne : p≠q) (on : aligned (direction (R n) i) p q=true) (baseOn : aligned (direction (R n) i) p base=true)
    (pg : p∈grid n) (qg : q∈grid n) (ph : point p∈host) (qh : point q∈host) (dis : ∀x,v.1=some x→v.2≠some x)
    (pair : ¬TwoLineRoots.bad (frozenMarks (siteRecord v)) p q) (T : List (Selector (R n)))
    (sub : T.Sublist (oneSelectors p (direction (R n) i) (List.finRange (inventory (R n)).length)++
      oneSelectors q (direction (R n) i) (List.finRange (inventory (R n)).length)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈U)
    (right : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈V)
    (mem : ∀s∈T,(s.root=p∧s.i∈U) ∨ (s.root=q∧s.i∈V))
    (sz : 2*Fintype.card (Slots p q U V)≤68+4*k₀) (ord : T.length≤k₀) :
    let b:=direction (R n) i;let D:=indexes (R n) (keepForced b);let m:=(HostTransfer.modelData E).model;let k : Slots p q U V:=⟨key p i,pi⟩
    let A (F : Table n host p q U V):=tableAxes F p D++tableAxes F q D
    let w (F : Table n host p q U V):=candidateFactor (candidateHook p pg ph i pi) m F*lineResponse m F p D*
      (candidateFactor (candidateHook q qg qh i qi) m F*lineResponse m F q D)
    let Rv:=siteRecord v
    MergedRootLines.selectionCount (k₀) (SecondGeometry.directions (R n)).card*
      ((|(∑F∈Finset.univ.filter (fun F : Table n host p q U V=>F k=v),w F*(tableLaw E F*signedLeaves F (HostMergedRootLines.modelVacancies E) T (A F)))-
        m.recordDensity b base Rv/(n:ℚ)^recordSize Rv*retainedReference m p (.fixed b Rv) b*retainedReference m q (.fixed b Rv) b*positiveProduct E T|:ℚ):ℝ)
      ≤2*sourceError n E.H k₀/(n:ℝ)^recordSize Rv:=by
  intro b D m k A w Rv;let P:=frozenTemplate k v
  let Y:=Finset.univ.filter (fun F : Table n host p q U V=>F k=v)
  let norms:=(2*m.G p)⁻¹*(2*m.G q)⁻¹
  let pay (F : Table n host p q U V):=norms*frozenTablePay E k v true b T F
  have own : i∈D:=index_mem i _ (by simp [keepForced,b])
  have slot : k=firstSlot p q U V ⟨i,left i own⟩:=rfl
  have cleanP:=clean_frozen_roots k rfl on v dis pair
  have raw (F : Table n host p q U V):=raw_frozen_readout E F i (left i own) (right i own) k slot v ne on T sub left right mem
  have baseCap (F) (_fy : F∈Y) : |w F|≤outerRootCap E.H:=by
    dsimp only [w];rw [abs_mul]
    apply (mul_le_mul (candidate_response_bound E lw window.first window.second p pg ph i pi b F)
      (candidate_response_bound E lw window.first window.second q qg qh i qi b F) (abs_nonneg _) (by positivity [E.width])).trans_eq
    unfold outerRootCap;ring
  have bound (F) (fy : F∈Y) : |pay F|≤outerRootCap E.H:=by
    have hit:=(Finset.mem_filter.mp fy).2
    dsimp only [pay,norms];rw [raw,if_pos hit];exact dual_raw_bound E lw window F b pg qg ph qh T
  have exactRead F (fy : F∈Y) (cF : CleanDemands (demands n host p q U V F)) (safe : ¬charged P F) :
      w F*signedLeaves F (HostMergedRootLines.modelVacancies E) T (A F)=pay F:=by
    have hit:=(Finset.mem_filter.mp fy).2
    obtain ⟨nd,regular⟩:=frozen_clean_reads E k rfl on v F pair cF safe T sub
    obtain ⟨ab,cd⟩:=free_candidate_factor E.window.positiveR b m F pg qg ph qh i pi qi left right cF
    have one:=dual_no_shared E F D T regular nd
    dsimp only [w,pay,norms];rw [ab,cd,raw,if_pos hit,←one];ring
  have cmp:=remaining_table_loss E k₀ window P cleanP Y (fun F mem=>extends_frozen k v F (Finset.mem_filter.mp mem).2)
    A T sz dim0 ord w pay baseCap bound exactRead
  have full : ∑F∈Y,tableLaw E F*pay F=norms*∑F : Table n host p q U V,tableLaw E F*frozenTablePay E k v true b T F:=by
    rw [Finset.sum_filter,Finset.mul_sum];apply Finset.sum_congr rfl;intro F _
    by_cases yes:F k=v
    · rw [if_pos yes];dsimp only [pay];ring
    · rw [if_neg yes,raw,if_neg yes];ring
  have ref:=two_frozen_expectation E i (left i own) (right i own) k slot v base ne on baseOn ((HostThird.mem_sites _ _).mpr ⟨grid_point pg,ph⟩) ((HostThird.mem_sites _ _).mpr ⟨grid_point qg,qh⟩) T sub left right mem
  rw [full,ref] at cmp
  simpa only [P,prescribed_frozen] using cmp

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
