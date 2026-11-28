import NoFourOnACircleV3_3_HostChargedOuterLaw
import NoFourOnACircleV3_3_HostAllMovingTables
import NoFourOnACircleV3_3_HostPaperTrialConditions
import NoFourOnACircleV3_3_HostCleanPartnerLabels
import NoFourOnACircleV3_3_HostFourColourTable

/-! # Independent probability of all nonregular complete tables over two compulsory sites -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 600000

theorem good_clean_read {c n host} {e f : Chord} {U V : Finset (Index (R n))} (E : HostPopulation.Construction c n host)
    (h : @Forced (R n) n host e.1 f.1 U V e) (t : @Forced (R n) n host e.1 f.1 U V f)
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) (common : t.i=h.i) (ne : e.2≠e.1)
    (F : @Table (R n) n host e.1 f.1 U V) (x y : Bool) (hx : tagged h.partner F x) (hy : tagged t.partner F y)
    (clean : CleanDemands (demands n host e.1 f.1 U V F)) (safe : ¬charged (partnersTemplate h.partner t.partner x y) F)
    (T : List (Selector (R n))) (sub : T.Sublist (allSelectors (R n) e f (direction (R n) h.i)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) h.i)),j∈U)
    (right : ∀j∈indexes (R n) (keepForced (direction (R n) h.i)),j∈V) :
    goodRead h t F (indexes (R n) (keepForced (direction (R n) h.i))) T:=by
  have absent:=clean_remove_candidates E.window.positiveR (direction (R n) h.i) h t F clean left right
  have lh:=clean_hook_exclusive F clean h.partner;have rh:=clean_hook_exclusive F clean t.partner
  refine ⟨absent.1,absent.2,lh,rh,?_⟩
  intro a b h₁ h₂;obtain rfl:=lh a x h₁ hx;obtain rfl:=rh b y h₂ hy
  obtain ⟨sel,nd,avoid⟩:=paper_trial_conditions E h t reg common ne a b F h₁ h₂ clean safe T sub
  exact ⟨nd,avoid,sel⟩

theorem table_mass_budget {c n host p q U V} (E : HostPopulation.Construction c n host) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(HostTransfer.modelData E).model.occupancy a ∧ (HostTransfer.modelData E).model.occupancy a≤1)
    (P : @Table (R n) n host p q U V) (clean : CleanDemands (demands n host p q U V P))
    (rank : 2*Fintype.card (Slots p q U V)≤R n) (Y : Finset (Table n host p q U V))
    (ext : ∀F∈Y,extendsRecord P F)
    (bad : ∀F∈Y,CleanDemands (demands n host p q U V F)→charged P F) :
    let m:=Fintype.card (Slots p q U V);let s:=prescribed (demands n host p q U V P);let d:=(SecondGeometry.directions (R n)).card
    ∑F∈Y,tableLaw E F≤(dirtyFactor E.H m s d+movingFactor E.H m s (16*(m+1)^4*(s+2)^4))/(n:ℚ)^(s+1):=by
  intro m s d
  let C:=fun F : Table n host p q U V=>CleanDemands (demands n host p q U V F)
  let right:=fun F : Table n host p q U V=> tableLaw E F
  have mass (F : Table n host p q U V) : |tableLaw E F*signedLeaves F (modelVacancies E) [] []|=right F:=by
    simp [signedLeaves,modelVacancies,HostFrozenLine.Local.modelVacancies,right,abs_of_nonneg (tableLaw_nonneg E α β F)]
  have hd:=dirty_outer_budget E α β trial P clean rank (Y.filter (fun F=>¬C F)) (fun F mem=>ext _ (Finset.mem_filter.mp mem).1)
    (fun F mem=>(Finset.mem_filter.mp mem).2) [] (fun _=>[]) (fun _=>0) (fun _=>1) 1 zero_le_one
    (fun _ _=>by norm_num) (fun _ _=>by norm_num)
  have hm:=charged_outer_law E α β trial P clean rank (Y.filter C) (fun F mem=>ext _ (Finset.mem_filter.mp mem).1)
    (fun F mem=>bad F (Finset.mem_filter.mp mem).1 (Finset.mem_filter.mp mem).2) [] (fun _=>[]) (fun _=>0) (fun _=>1) 1 zero_le_one
    (fun _ _=>by norm_num) (fun _ _=>by norm_num)
  simp only [zero_mul,abs_zero,zero_add,one_mul,mass,List.length_nil,pow_zero] at hd hm
  have eq:=Finset.sum_filter_add_sum_filter_not Y C right
  change Y.sum right≤_
  rw [←eq]
  apply (add_le_add hm hd).trans_eq
  unfold dirtyFactor movingFactor
  dsimp only [s,m,d]
  push_cast
  ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
