import NoFourOnACircleV3_3_HostTableTrialPlan
import NoFourOnACircleV3_3_HostOrdinaryTableGates

/-! # Canonical independent trial plan for a two-root axis moment -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

def Forced.slot {r n host p q U V e} (h : @Forced r n host p q U V e) : Slots p q U V:=⟨key e.1 h.i,h.member⟩

def Forced.value {r n host p q U V e} (h : @Forced r n host p q U V e) : carrier n host p q U h.slot.val :=
  markAt p q e.1 U V h.i h.member e.2 h.point₂ h.host₂ h.alignedPair

def testLabel {r} (T : List (Selector r)) (k : Key r) (tag : Bool) :=
  T.any (fun s=>decide (key s.root s.i=k ∧ s.label=tag))

/-- Each geometric line has one trial. Both labels of the forced
reflection orientation and all four special orientations are kept.
Every remaining line requests exactly its selected ordinary labels. -/
def pairPlan {r n host p q U V e f} (h : @Forced r n host p q U V e) (t : Forced n host p q U V f)
    (b : Direction) (T : List (Selector r)) (left right : Bool) (k : Slots p q U V) : TrialRole (carrier n host p q U k.val) :=
  if e₁ : k=h.slot then e₁.symm ▸ (TrialRole.forced left h.value)
  else if e₂ : k=t.slot then e₂.symm ▸ (TrialRole.forced right t.value)
  else if keepForced b (direction r k.val.1) then .kept else .positives (testLabel T k.val false) (testLabel T k.val true)

theorem pair_allowed {r n host p q U V e f} (h : @Forced r n host p q U V e) (t : Forced n host p q U V f)
    (b : Direction) (T : List (Selector r)) (left right : Bool) (k : Slots p q U V) :
    (pairPlan h t b T left right k).allowed (direction r k.val.1) := by
  by_cases a:k=h.slot
  · subst k;simp [pairPlan,TrialRole.allowed]
  · by_cases c:k=t.slot
    · subst k;simp [pairPlan,a,TrialRole.allowed]
    · cases h:keepForced b (direction r k.val.1) with
      | true=>simp [pairPlan,a,c,h,TrialRole.allowed]
      | false=>simpa [pairPlan,a,c,h,TrialRole.allowed] using keepForced_full b _ h

theorem forced_roles {r n host p q U V e f} (h : @Forced r n host p q U V e) (t : Forced n host p q U V f)
    (ne : h.slot≠t.slot) (b : Direction) (T : List (Selector r)) (left right : Bool) :
    pairPlan h t b T left right h.slot=.forced left h.value ∧ pairPlan h t b T left right t.slot=.forced right t.value := by
  simp [pairPlan,Ne.symm ne]

theorem distinct_root_forcings {r n host p q U V e f} (h : @Forced r n host p q U V e) (t : Forced n host p q U V f)
    (regular : ¬Exceptional (inventory r).toFinset e f) : h.slot≠t.slot := by
  intro eq
  have eqv : key e.1 h.i=key f.1 t.i:=congrArg Subtype.val eq
  have eidx : h.i=t.i:=congrArg Prod.fst eqv
  have offset:=congrArg Prod.snd eqv
  change intercept (direction r h.i) e.1=intercept (direction r t.i) f.1 at offset
  rw [←eidx] at offset
  exact regular_endpoints regular false false h.i ((intercept_iff ..).mp offset)

def planPay {c n host p q U V e f} (E : HostPopulation.Construction c n host) (h : @Forced (R n) n host p q U V e) (t : Forced n host p q U V f)
    (b : Direction) (T : List (Selector (R n))) (left right : Bool) (F : Table n host p q U V) :=
  ∏k : Slots p q U V,trialPay (n:=n) (HostTransfer.modelData E).model (direction (R n) k.val.1) (pivot p q U k.val) (pairPlan h t b T left right k) (F k)

def planMean {c n host p q U V e f} (E : HostPopulation.Construction c n host) (h : @Forced (R n) n host p q U V e) (t : Forced n host p q U V f)
    (b : Direction) (T : List (Selector (R n))) (left right : Bool) :=
  ∏k : Slots p q U V,trialMean E (direction (R n) k.val.1) (pivot p q U k.val) (pairPlan h t b T left right k)

theorem pair_plan_mean {c n host p q U V e f} (E : HostPopulation.Construction c n host) (h : @Forced (R n) n host p q U V e) (t : Forced n host p q U V f)
    (pg : p∈(HostTransfer.modelData E).sites) (qg : q∈(HostTransfer.modelData E).sites) (b : Direction) (T : List (Selector (R n))) (left right : Bool) :
    (∑F : Table n host p q U V,tableLaw (p:=p) (q:=q) (U:=U) (V:=V) E F*planPay E h t b T left right F)=planMean E h t b T left right :=
  plan_expectation E p q pg qg U V _ (pair_allowed h t b T left right)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
