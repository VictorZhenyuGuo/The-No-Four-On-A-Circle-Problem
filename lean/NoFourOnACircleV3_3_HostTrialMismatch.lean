import NoFourOnACircleV3_3_HostFourColourTable
import NoFourOnACircleV3_3_HostPhysicalFixedRoots

/-! # Only paid exceptional outer tables contribute to the difference from the manuscript reference -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

def dirtyRead {r n host e f U V} (h : @Forced r n host e.1 f.1 U V e) (t : Forced n host e.1 f.1 U V f)
    (F : Table n host e.1 f.1 U V) (D : List (Index r)) (T : List (Selector r)) :=
  isOld h.partner F ∧ isOld t.partner F ∧ ¬goodRead h t F D T

/-- Exact expectation difference, on the original compulsory directions, against
the Section 5 manuscript reference. Every summand left has both old partners. -/
theorem residual_integral {c n host} {e f : Chord} {U V : Finset (Index (R n))} (E : HostPopulation.Construction c n host)
    (h : @Forced (R n) n host e.1 f.1 U V e) (t : @Forced (R n) n host e.1 f.1 U V f)
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) (common : t.i=h.i)
    (ne : e.2≠e.1) (nf : f.2≠f.1) (same : ProbeGraph.axisOf f.1 f.2=ProbeGraph.axisOf e.1 e.2)
    (T : List (Selector (R n))) (sub : T.Sublist (allSelectors (R n) e f (direction (R n) h.i)))
    (left : ∀i∈indexes (R n) (keepForced (direction (R n) h.i)),i∈U)
    (right : ∀i∈indexes (R n) (keepForced (direction (R n) h.i)),i∈V)
    (members : ∀s∈T,(s.root=e.1 ∧ s.i∈U) ∨ (s.root=f.1 ∧s.i∈V)) :
    let b:=direction (R n) h.i;let keep:=keepForced b;let D:=indexes (R n) keep;let m:=(HostTransfer.modelData E).model
    let a:=ProbeGraph.axisOf e.1 e.2
    let realPay (F : Table n host e.1 f.1 U V):=twoRootCoefficient h t m keep keep F*signedLeaves F (modelVacancies E) T (twoRootAxes e f keep keep F)
    let refPay (F : Table n host e.1 f.1 U V):=(1-m.occupancy a)*rootNorm m e f*∑x : Bool,∑y : Bool,planPay E h t b T x y F
    (∑F,tableLaw E F*realPay F)-
      (1-m.occupancy a)*(∑x : Bool,partnerPart E e b x)*(∑y : Bool,partnerPart E f b y)*positiveProduct E T=
    ∑F∈Finset.univ.filter (fun F=>dirtyRead h t F D T),tableLaw E F*(realPay F-refPay F) :=by
  intro b keep D m a realPay refPay
  have ref:=four_partner_expectation E h t reg common a T sub left right members
  change (∑F,tableLaw E F*refPay F)=_ at ref
  rw [←ref,←Finset.sum_sub_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl;intro F _
  by_cases bad:dirtyRead h t F D T
  · rw [if_pos bad];ring
  · rw [if_neg bad]
    have good (l : isOld h.partner F) (r : isOld t.partner F) : goodRead h t F D T:=by by_contra z;exact bad ⟨l,r,z⟩
    have eq:=unlabelled_table E h t F T reg common ne nf same sub left right members good
    have read : realPay F=refPay F:=by simpa only [realPay,refPay,twoRootCoefficient,twoRootAxes,mul_assoc,D,b,keep,m,a] using eq
    rw [read,sub_self]

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
