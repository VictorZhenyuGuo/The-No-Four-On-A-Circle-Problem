import NoFourOnACircleV3_2_SharedTrialResponse
import NoFourOnACircleV3_2_OrdinaryTrialMass
import NoFourOnACircleV3_2_TableRectangles

/-! # One independent experiment for full, forced, and positive ordinary line records -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

inductive TrialRole (β : Type*)
  | kept
  | forced (tag : Bool) (partner : β)
  | positives (first second : Bool)

def TrialRole.allowed {β : Type*} (d : Direction) : TrialRole β→Prop
  | .positives _ _ => special d=false
  | _=>True

def trialPay {n} (m : Model) (d p : Site) (role : TrialRole (line n (point d) (point p)))
    (w : Option (line n (point d) (point p))×Option (line n (point d) (point p))) : ℚ :=
  match role with
  | .kept =>m.response d p (siteRecord w) true none
  | .forced tag u =>if (if tag then w.2 else w.1)=some u then m.response d p (siteRecord w) true (some tag) else 0
  | .positives a b =>(if a then markHit m d p w.1 else 1)*(if b then markHit m d p w.2 else 1)

def trialMean {c n} (E : Construction c n) (d p : Site) : TrialRole (line n (point d) (point p))→ℚ
  | .kept=>(model E).freeResponse d p
  | .forced tag u=>((if tag then E.β else E.α)/n)*(model E).partnerResponse d p tag (loc u.val)
  | .positives a b=>(if a then referenceSlot E ⟨p,d,false⟩ else 1)*(if b then referenceSlot E ⟨p,d,true⟩ else 1)

private theorem pin_pos {β : Type*} [Fintype β] [DecidableEq β] (tag : Bool) (u : β) (w g : Option β→Option β→ℚ) :
    (∑x,∑y,w x y*(if (if tag then y else x)=some u then g x y else 0))=
      ∑v,w (fixedEntry tag u v).1 (fixedEntry tag u v).2*g (fixedEntry tag u v).1 (fixedEntry tag u v).2 := by
  cases tag with
  | false=>
    rw [Finset.sum_eq_single (some u)]
    · simp [fixedEntry]
    · intro x _ ne;simp [ne]
    · exact fun z=>(z (Finset.mem_univ _)).elim
  | true=>
    rw [Finset.sum_comm,Finset.sum_eq_single (some u)]
    · simp [fixedEntry]
    · intro y _ ne;simp [ne]
    · exact fun z=>(z (Finset.mem_univ _)).elim

theorem trial_integration {c n} (E : Construction c n) (i : Index (R n)) (p : Site) (pg : p∈grid n)
    (r : TrialRole (line n (point (direction (R n) i)) (point p))) (legal : r.allowed (direction (R n) i)) :
    let d:=direction (R n) i;let L:=line n (point d) (point p)
    (∑w : Option L×Option L,independent (atLine d p w.1 w.2) E.α E.β E.H*trialPay (model E) d p r w)=trialMean E d p r := by
  intro d L
  rw [Fintype.sum_prod_type]
  cases r with
  | kept => exact reference_entry_sum E i p pg (fun r=>(model E).response d p r true none)
  | positives a b=> exact ordinary_trials E i p pg legal a b
  | forced tag z=>
    change (∑x : Option L,∑y : Option L,independent (atLine d p x y) E.α E.β E.H*(if (if tag then y else x)=some z then (model E).response d p (siteRecord (x,y)) true (some tag) else 0))=_
    rw [pin_pos tag z (fun x y=>independent (atLine d p x y) E.α E.β E.H) (fun x y=>(model E).response d p (siteRecord (x,y)) true (some tag))]
    exact reference_partner_sum E i p tag z

/-- Distinct root-line slots use independent records. The forced-site
probabilities, free response and each selected ordinary failure mass
in this product are exactly the manuscript's one-root quantities. -/
theorem plan_expectation {c n} (E : Construction c n) (p q : Site) (pg : p∈grid n) (qg : q∈grid n)
    (U V : Finset (Index (R n))) (roles : (k : Slots p q U V)→TrialRole (carrier n p q U k.val))
    (legal : ∀k,(roles k).allowed (direction (R n) k.val.1)) :
    (∑F : Table n p q U V,tableLaw (p:=p) (q:=q) (U:=U) (V:=V) E F*∏k : Slots p q U V,trialPay (n:=n) (model E) (direction (R n) k.val.1) (pivot p q U k.val) (roles k) (F k))=
      ∏k : Slots p q U V,trialMean E (direction (R n) k.val.1) (pivot p q U k.val) (roles k) := by
  simp only [tableLaw,←Finset.prod_mul_distrib]
  let f (k : Slots p q U V) (w : Option (carrier n p q U k.val)×Option (carrier n p q U k.val)):=
    independent (atLine (direction (R n) k.val.1) (pivot p q U k.val) w.1 w.2) E.α E.β E.H*trialPay (model E) _ _ (roles k) w
  change (∑F : Table n p q U V,∏k,f k (F k))=_
  refine (Fintype.prod_sum f).symm.trans ?_
  apply Finset.prod_congr rfl;intro k _
  apply trial_integration E k.val.1 (pivot p q U k.val) _ (roles k) (legal k)
  unfold pivot;split <;> assumption

end
end NoFourCircle.ThirdLayer.MergedRootLines
