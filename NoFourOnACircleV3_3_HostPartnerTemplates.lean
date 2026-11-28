import NoFourOnACircleV3_3_HostOuterPositiveCost
import NoFourOnACircleV3_3_HostForcedRootTable

/-! # Two compulsory positive labels in the regular-axis table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PaperScale HostFrozenLine TwoColourPopulation
noncomputable section
attribute [local instance] Classical.propDecidable

def Hook.slot {r n host p q U V} (h : @Hook r n host p q U V) : Slots p q U V := ⟨key h.root h.i,h.member⟩

def Hook.position {r n host p q U V} (h : @Hook r n host p q U V) : carrier n host p q U h.slot.val :=
  markAt p q h.root U V h.i h.member h.mark h.board h.allowed h.parallel

def chosenLabel {α : Type*} (b : Bool) (x : α) : Option α×Option α :=
  if b then (none,some x) else (some x,none)

def partnersTemplate {r n host p q U V} (h t : @Hook r n host p q U V) (i j : Bool) : Table n host p q U V :=
  Function.update (Function.update (fun _=>(none,none)) h.slot (chosenLabel i h.position)) t.slot (chosenLabel j t.position)

private theorem chosen_extends {L : Type*} (b : Bool) (x : L) (v : Option L×Option L) (hit : hasLabel b v x) :
    retainsOption (chosenLabel b x).1 v.1 ∧ retainsOption (chosenLabel b x).2 v.2 := by
  cases b <;> simpa [retainsOption,chosenLabel,hasLabel] using hit

theorem extends_partners {r n host p q U V} (h t : @Hook r n host p q U V) (i j : Bool)
    (F : Table n host p q U V) (first : tagged h F i) (second : tagged t F j) : extendsRecord (partnersTemplate h t i j) F := by
  intro k
  by_cases a:k=t.slot
  · subst k
    simpa only [partnersTemplate,Function.update_self] using chosen_extends j t.position (F t.slot) second
  · rw [partnersTemplate,Function.update_of_ne a]
    by_cases b:k=h.slot
    · subst k
      simpa only [Function.update_self] using chosen_extends i h.position (F h.slot) first
    · rw [Function.update_of_ne b];simp [retainsOption]

theorem prescribed_partners {r n host p q U V} (h t : @Hook r n host p q U V) (distinct : h.slot≠t.slot) (i j : Bool) :
    prescribed (demands n host p q U V (partnersTemplate h t i j))=2 := by
  classical
  let P:=partnersTemplate h t i j
  have term (k : Slots p q U V) : size (P k).1 (P k).2=(if k=h.slot then 1 else 0)+(if k=t.slot then 1 else 0) := by
    by_cases b:k=t.slot
    · subst k;simp only [P,partnersTemplate,Function.update_self,if_neg distinct.symm,if_true]
      cases j <;> rfl
    · by_cases a:k=h.slot
      · subst k;simp only [P,partnersTemplate,Function.update_of_ne b,Function.update_self,if_neg b,if_true]
        cases i <;> rfl
      · simp [P,partnersTemplate,a,b,size]
  change ∑k,size (P k).1 (P k).2=2
  simp_rw [term,Finset.sum_add_distrib]
  simp

/-- Each of the four choices of compulsory label pays two powers of n
after every other line has been summed, including every optional mark. -/
theorem two_partner_budget {r n host p q U V} (nn : 0<n) (h t : @Hook r n host p q U V) (distinct : h.slot≠t.slot) (i j : Bool)
    (B : Finset (Table n host p q U V)) (tag : ∀F∈B,tagged h F i ∧ tagged t F j) :
    ∑F∈B,1/(n:ℚ)^prescribed (demands n host p q U V F)≤4^(Fintype.card (Slots p q U V))/(n:ℚ)^2 := by
  have e:=positive_table_cost nn (partnersTemplate h t i j) B (fun F hf=>extends_partners h t i j F (tag F hf).1 (tag F hf).2)
  simpa only [prescribed_partners h t distinct i j] using e

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
