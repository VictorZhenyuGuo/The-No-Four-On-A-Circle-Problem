import NoFourOnACircleV3_3_HostIndependentTableLoss
import NoFourOnACircleV3_3_HostTrialMismatch
import NoFourOnACircleV3_3_HostPlanWeights
import NoFourOnACircleV3_3_HostBothPartnerIntegrals

/-! # Total independent error on the actual reflected pair and all four compulsory colours -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

theorem all_dirty_mass {c n host} (E : HostPopulation.Construction c n host) (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(HostTransfer.modelData E).model.occupancy a ∧ (HostTransfer.modelData E).model.occupancy a≤1)
    (i : Index (R n)) (z : ℤ) (e f : Chord)
    (eh : e∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (fh : f∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) {U V : Finset (Index (R n))}
    (h : @Forced (R n) n host e.1 f.1 U V e) (t : @Forced (R n) n host e.1 f.1 U V f)
    (common : t.i=h.i) (ne : e.2≠e.1) (rank : 2*Fintype.card (Slots e.1 f.1 U V)≤R n)
    (T : List (Selector (R n))) (sub : T.Sublist (allSelectors (R n) e f (direction (R n) h.i)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) h.i)),j∈U)
    (right : ∀j∈indexes (R n) (keepForced (direction (R n) h.i)),j∈V) :
    let D:=indexes (R n) (keepForced (direction (R n) h.i));let m:=Fintype.card (Slots e.1 f.1 U V)
    let d:=(SecondGeometry.directions (R n)).card
    ∑F∈Finset.univ.filter (fun F=>dirtyRead h t F D T),tableLaw E F≤
      4*((dirtyFactor E.H m 2 d+movingFactor E.H m 2 (16*(m+1)^4*(2+2)^4))/(n:ℚ)^3):=by
  intro D m d
  let cost:=(dirtyFactor E.H m 2 d+movingFactor E.H m 2 (16*(m+1)^4*(2+2)^4))/(n:ℚ)^3
  let w (F : Table n host e.1 f.1 U V):=if dirtyRead h t F D T then tableLaw E F else 0
  let tag (F : Table n host e.1 f.1 U V):=(tagChoice h.partner F,tagChoice t.partner F)
  let Y (a : Bool×Bool):=Finset.univ.filter (fun F=>w F≠0 ∧ tag F=a)
  have inside a F : F∈Y a↔w F≠0 ∧tag F=a:=Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have one (a : Bool×Bool) : ∑F∈Y a,w F≤cost:=by
    let P:=partnersTemplate h.partner t.partner a.1 a.2
    have failed F (mem : F∈Y a) : dirtyRead h t F D T:=by by_contra no;exact ((inside a F).mp mem).1 (if_neg no)
    have hits F (mem : F∈Y a) : tagged h.partner F a.1 ∧tagged t.partner F a.2:=by
      have ch:=((inside a F).mp mem).2
      exact ⟨congrArg Prod.fst ch ▸ tagChoice_ok h.partner F (failed F mem).1,congrArg Prod.snd ch ▸ tagChoice_ok t.partner F (failed F mem).2.1⟩
    have bd:=table_mass_budget E ai bi trial P (clean_partner_template i z e f eh fh reg U V h t a.1 a.2) rank (Y a)
      (fun F mem=>extends_partners _ _ _ _ F (hits F mem).1 (hits F mem).2) (fun F mem clean=>by
        by_contra safe
        exact (failed F mem).2.2 (good_clean_read E h t reg common ne F a.1 a.2 (hits F mem).1 (hits F mem).2 clean safe T sub left right))
    have sz:=prescribed_partners h.partner t.partner (distinct_partner_slots h t reg) a.1 a.2
    apply le_trans (Finset.sum_le_sum (fun F mem=>(if_pos (failed F mem) : w F=tableLaw E F).le)) _
    simpa only [P,sz] using bd
  rw [Finset.sum_filter];change (∑F,w F)≤4*cost;rw [sum_by_colour w tag Y inside]
  apply (Finset.sum_le_sum (fun a _=>one a)).trans_eq
  simp [Fintype.card_prod,nsmul_eq_mul]

theorem signed_leaf_cap {c n host p q U V} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p q U V)
    (trial : ∀a,0≤(HostTransfer.modelData E).model.occupancy a ∧ (HostTransfer.modelData E).model.occupancy a≤1) (T : List (Selector (R n))) (A : List Axis) :
    |signedLeaves F (modelVacancies E) T A|≤2^T.length:=by
  induction T generalizing A with
  | nil=>
    change |∏a∈A.toFinset,(1-(HostTransfer.modelData E).model.occupancy a)|≤1
    rw [abs_of_nonneg (Finset.prod_nonneg (fun a _=>sub_nonneg.mpr (trial a).2))]
    exact Finset.prod_le_one (fun a _=>sub_nonneg.mpr (trial a).2) (fun a _=>sub_le_self (1:ℚ) (trial a).1)
  | cons s T ih=>
    rw [signedLeaves,List.length_cons,pow_succ]
    exact (abs_sub ..).trans ((add_le_add (ih A) (ih (A++selectedAxes F s))).trans_eq (by ring))

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
