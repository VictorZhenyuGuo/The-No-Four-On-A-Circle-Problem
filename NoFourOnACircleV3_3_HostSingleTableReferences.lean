import NoFourOnACircleV3_3_HostSingleTableLoss
import NoFourOnACircleV3_3_HostRemoveSingleTag
import NoFourOnACircleV3_3_HostSingleTrialReadout
import NoFourOnACircleV3_3_HostFrozenPaperReference
import NoFourOnACircleV3_3_HostSingleOldIntegral

/-! # The integrated single-root comparison has exactly the original three conditional references -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

theorem pure_free_reference {c n host} (E : HostPopulation.Construction c n host) (p : Site) (pg : p∈(HostTransfer.modelData E).sites)
    (U : Finset (Index (R n))) (b : Direction) (T : List (Selector (R n)))
    (left : ∀j∈indexes (R n) (keepForced b),j∈U)
    (sub : T.Sublist (oneSelectors p b (List.finRange (inventory (R n)).length))) (included : ∀s∈T,s.i∈U) :
    (∑F : Table n host p p U ∅,tableLaw E F*rawSingle E F b T)=retainedReference (HostTransfer.modelData E).model p .free b*positiveProduct E T:=by
  let role (k : Slots p p U ∅):=unpinnedRole (β:=carrier n host p p U k.val) k.val b T
  let m:=(HostTransfer.modelData E).model
  have bridge F : rawSingle E F b T=(2*m.G p)⁻¹*roleTablePay E p U role F:=by rw [raw_single_free E F b T sub left included];rfl
  rw [←single_free_reference E p pg U b T left sub included,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro F _;rw [bridge];ring

theorem pure_frozen_reference {c n host} (E : HostPopulation.Construction c n host) (p : Site) (pg : p∈(HostTransfer.modelData E).sites)
    (U : Finset (Index (R n))) (i : Index (R n)) (hi : i∈U) (pi : key p i∈merged p p U ∅)
    (v : Option (carrier n host p p U (key p i))×Option (carrier n host p p U (key p i))) (base : Site)
    (alignBase : aligned (direction (R n) i) p base=true) (T : List (Selector (R n)))
    (sub : T.Sublist (oneSelectors p (direction (R n) i) (List.finRange (inventory (R n)).length)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈U) (included : ∀s∈T,s.i∈U) :
    let k : Slots p p U ∅:=⟨key p i,pi⟩;let b:=direction (R n) i;let m:=(HostTransfer.modelData E).model;let Y:=siteRecord v
    (∑F∈Finset.univ.filter (fun F : Table n host p p U ∅=>F k=v),tableLaw E F*rawSingle E F b T)=
      m.recordDensity b base Y/(n:ℚ)^recordSize Y*retainedReference m p (.fixed b Y) b*positiveProduct E T:=by
  intro k b m Y
  have slot : k=firstSlot p p U ∅ ⟨i,hi⟩:=rfl
  have raw (F : Table n host p p U ∅):=raw_single_frozen E F i hi k slot v T sub left included
  have closed:=one_frozen_expectation E i hi k slot v base alignBase pg T sub left included
  rw [←closed,Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl;intro F _
  by_cases eq:F k=v
  · rw [if_pos eq,raw,if_pos eq];dsimp only [rawSingle];ring
  · rw [if_neg eq,raw,if_neg eq];ring

theorem pure_old_reference {c n host} (E : HostPopulation.Construction c n host) (p : Site) (pg : p∈(HostTransfer.modelData E).sites)
    (U : Finset (Index (R n))) (i : Index (R n)) (hi : i∈U) (pi : key p i∈merged p p U ∅)
    (z : carrier n host p p U (key p i)) (non : loc z.val≠p) (tag : Bool) (T : List (Selector (R n)))
    (sub : T.Sublist (oneSelectors p (direction (R n) i) (List.finRange (inventory (R n)).length)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈U) (included : ∀s∈T,s.i∈U) :
    let k : Slots p p U ∅:=⟨key p i,pi⟩;let b:=direction (R n) i;let m:=(HostTransfer.modelData E).model
    (∑F∈Finset.univ.filter (fun F : Table n host p p U ∅=>hasLabel tag (F k) z),tableLaw E F*rawSingle E F b T)=
      (1-m.occupancy (ProbeGraph.axisOf p (loc z.val)))*
       (((if tag then E.β else E.α)/(n:ℚ))*retainedReference m p (.partner b tag (loc z.val)) b*positiveProduct E T):=by
  intro k b m;let D:=indexes (R n) (keepForced b);let a:=ProbeGraph.axisOf p (loc z.val)
  have di : i∈D:=index_mem i _ (by simp [keepForced,b])
  have nd : D.Nodup:=(List.nodup_finRange _).filter _
  have raw (F : Table n host p p U ∅):=raw_single_old E F i hi z tag T sub left included
  have closed:=single_old_branch E p pg U i hi z tag T left sub included
  rw [←closed,Finset.mul_sum,Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl;intro F _
  by_cases hit:hasLabel tag (F k) z
  · have has:=entry_has_site F p i pi tag z hit
    have factor:=drop_unlabelled m F p (loc z.val) i tag non has D di nd
    rw [if_pos hit,raw,if_pos (show hasLabel tag (F (firstSlot p p U ∅ ⟨i,hi⟩)) z from hit)]
    change tableLaw E F*((2*m.G p)⁻¹*(policyProduct m F p D (fun _=>none)*(T.map (hitValue m F)).prod))=_
    rw [factor];ring
  · rw [if_neg hit,raw,if_neg (show ¬hasLabel tag (F (firstSlot p p U ∅ ⟨i,hi⟩)) z from hit)];ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
