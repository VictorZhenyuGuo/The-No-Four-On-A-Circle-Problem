import NoFourOnACircleV3_2_IndependentTableLoss
import NoFourOnACircleV3_2_TrialMismatch
import NoFourOnACircleV3_2_PlanWeights
import NoFourOnACircleV3_2_BothPartnerIntegrals

/-! # Total independent error on the actual reflected pair and all four compulsory colours -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine FrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

theorem all_dirty_mass {c n} (E : Construction c n) (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    (i : Index (R n)) (z : ℤ) (e f : Chord)
    (eh : e∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (fh : f∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) {U V : Finset (Index (R n))}
    (h : @Forced (R n) n e.1 f.1 U V e) (t : @Forced (R n) n e.1 f.1 U V f)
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
  let w (F : Table n e.1 f.1 U V):=if dirtyRead h t F D T then tableLaw E F else 0
  let tag (F : Table n e.1 f.1 U V):=(tagChoice h.partner F,tagChoice t.partner F)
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

theorem signed_leaf_cap {c n p q U V} (E : Construction c n) (F : @Table (R n) n p q U V)
    (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1) (T : List (Selector (R n))) (A : List Axis) :
    |signedLeaves F (modelVacancies E) T A|≤2^T.length:=by
  induction T generalizing A with
  | nil=>
    have g₀ : 0≤modelVacancies E A.toFinset:=Finset.prod_nonneg (fun a _=>sub_nonneg.mpr (trial a).2)
    simpa only [signedLeaves,List.length_nil,pow_zero,abs_of_nonneg g₀] using
      (Finset.prod_le_one (s:=A.toFinset) (fun a _=>sub_nonneg.mpr (trial a).2) (fun a _=>sub_le_self (1:ℚ) (trial a).1))
  | cons s T ih=>
    rw [signedLeaves,List.length_cons,pow_succ]
    exact (abs_sub ..).trans ((add_le_add (ih A) (ih (A++selectedAxes F s))).trans_eq (by ring))

end
end NoFourCircle.ThirdLayer.MergedRootLines
