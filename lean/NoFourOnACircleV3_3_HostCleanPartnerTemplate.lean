import NoFourOnACircleV3_3_HostMergedIntersections
import NoFourOnACircleV3_3_HostPartnerTemplates

/-! # The baseline for every regular reflected pair satisfies the local geometry -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy HostFrozenLine PopulationTransfer
open PaperScale HostFrozenLine.Local MomentVacancy JointPattern.Codegree JointPattern.Grid
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000

theorem distinct_partner_slots {r n : ℕ} {host : Finset GridPoint} {e f : Chord} {U V : Finset (Index r)} (he : @Forced r n host e.1 f.1 U V e) (hf : Forced n host e.1 f.1 U V f)
    (regular : ¬Exceptional (inventory r).toFinset e f) : he.partner.slot≠hf.partner.slot := by
  intro h
  have eq : key e.1 he.i=key f.1 hf.i := congrArg (fun k : Slots e.1 f.1 U V=>k.val) h
  have ki:=congrArg Prod.fst eq
  change he.i=hf.i at ki
  have kv:=congrArg Prod.snd eq
  change intercept (direction r he.i) e.1=intercept (direction r hf.i) f.1 at kv
  rw [ki] at kv
  exact regular_endpoints regular false false hf.i ((intercept_iff (direction r hf.i) e.1 f.1).mp kv)

theorem template_mark {r n host p q U V} (h t : @Hook r n host p q U V) (i j : Bool) (k : Slots p q U V)
    (x : GridPoint) (mem : x∈members (r:=demands n host p q U V (partnersTemplate h t i j) k) ((partnersTemplate h t i j) k)) :
    (k=h.slot ∧ loc x=h.mark) ∨ (k=t.slot ∧ loc x=t.mark) := by
  by_cases b:k=t.slot
  · subst k;right;refine ⟨rfl,?_⟩
    change x∈points ((partnersTemplate h t i j t.slot).1)++points ((partnersTemplate h t i j t.slot).2) at mem
    rw [partnersTemplate,Function.update_self] at mem
    cases j <;> simp [chosenLabel,points,Hook.position,markAt] at mem <;> subst x <;> rfl
  · by_cases a:k=h.slot
    · subst k;left;refine ⟨rfl,?_⟩
      change x∈points ((partnersTemplate h t i j h.slot).1)++points ((partnersTemplate h t i j h.slot).2) at mem
      rw [partnersTemplate,Function.update_of_ne b,Function.update_self] at mem
      cases i <;> simp [chosenLabel,points,Hook.position,markAt] at mem <;> subst x <;> rfl
    · simp [members,partnersTemplate,a,b,points] at mem

theorem desired_partners {r n host p q U V} (h t : @Hook r n host p q U V) (i j : Bool) :
    desired (demands n host p q U V (partnersTemplate h t i j))⊆({h.mark,t.mark}:Finset Site) := by
  intro z hz
  obtain ⟨k,x,hx,rfl⟩:=(needed_iff ..).mp hz
  rcases template_mark h t i j k x hx with e|e <;> simp [e.2]

private theorem no_pair {r n host p q U V} (h t : @Hook r n host p q U V) (i j : Bool) (k : Slots p q U V)
    (x y : GridPoint) : x∈points ((partnersTemplate h t i j k).1)→ y∉points ((partnersTemplate h t i j k).2) := by
  by_cases b:k=t.slot
  · subst k;rw [partnersTemplate,Function.update_self];cases j <;> simp [chosenLabel,points]
  · by_cases a:k=h.slot
    · subst k;rw [partnersTemplate,Function.update_of_ne b,Function.update_self];cases i <;> simp [chosenLabel,points]
    · simp [partnersTemplate,a,b,points]

theorem clean_partner_template {n host} (i : Index (R n)) (z : ℤ) (e f : Chord)
    (eh : e∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (fh : f∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (regular : ¬Exceptional (inventory (R n)).toFinset e f) (U V : Finset (Index (R n)))
    (he : Forced n host e.1 f.1 U V e) (hf : Forced n host e.1 f.1 U V f) (a b : Bool) :
    CleanDemands (demands n host e.1 f.1 U V (partnersTemplate he.partner hf.partner a b)) := by
  let P:=partnersTemplate he.partner hf.partner a b
  let D:=demands n host e.1 f.1 U V P
  have labels (k) (x) (hx : x∈members (r:=D k) (P k)) :
      (k=he.partner.slot ∧ loc x=e.2) ∨ (k=hf.partner.slot ∧ loc x=f.2) := template_mark he.partner hf.partner a b k x hx
  have own : desired D⊆({e.2,f.2}:Finset Site) := by
    intro s hs
    obtain ⟨k,x,hx,rfl⟩:=(needed_iff _ _ _).mp hs
    rcases labels k x hx with h|h <;> simp [h.2]
  apply clean_merged P ((anchors_avoid_shared i z e f eh fh regular U V).mono_left own)
  intro hit
  rcases hit with ⟨k,x,h₁,h₂⟩|⟨k,l,kl,x,hx,y,hy,al⟩|⟨k,_,_,x,hx,y,hy,_⟩
  · exact no_pair he.partner hf.partner a b k x x h₁ h₂
  · obtain ⟨_,d,din,align⟩:=al
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp din)
    obtain ⟨j,eq⟩:=List.mem_iff_get.mp hv
    change (direction (R n) j)=v at eq
    have along : aligned v (loc x) (loc y)=true :=decide_eq_true align
    rw [←eq] at along
    rcases labels k x hx with l₁|l₁ <;> rcases labels l y hy with l₂|l₂
    · exact kl (l₁.1.trans l₂.1.symm)
    · rw [l₁.2,l₂.2] at along;exact regular_endpoints regular true true j along
    · rw [l₁.2,l₂.2] at along
      exact regular_endpoints regular true true j ((intercept_iff ..).mp ((intercept_iff ..).mpr along).symm)
    · exact kl (l₁.1.trans l₂.1.symm)
  · exact no_pair he.partner hf.partner a b k y x hy hx

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
