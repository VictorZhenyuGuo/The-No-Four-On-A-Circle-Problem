import NoFourOnACircleV3_3_HostPhysicalFixedRoots
import NoFourOnACircleV3_2_NaturalRootTable

/-! # The actual host two-root inventory and its original-order resource bound -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable
export MergedRootLines (sides side_keys domain_size index_mem)

theorem real_axis_pair {c n host} (E : HostPopulation.Construction c n host) (m : Model) (dm : m.dirs=inventory (R n))
    (i : Index (R n)) (z : ℤ) (e f : Chord)
    (eOn : e∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (fOn : f∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (eHost : point e.1∈host ∧ point e.2∈host) (fHost : point f.1∈host ∧ point f.2∈host)
    (T : List (Selector (R n))) (roots : ∀s∈T,s.root=e.1 ∨ s.root=f.1) :
    let keep:=keepForced (direction (R n) i)
    let U:=(sides e.1 keep keep T).1;let V:=(sides e.1 keep keep T).2
    ∃ he : Forced n host e.1 f.1 U V e,∃hf : Forced n host e.1 f.1 U V f,
      Fintype.card (Slots e.1 f.1 U V)≤10+T.length ∧
      (∀F : Table n host e.1 f.1 U V,(twoRootAxes e f keep keep F).length≤20) ∧
      (∑j∈HostTransfer.atoms E,E.population.mass j*eval (HostTransfer.first E j) (HostTransfer.second E j)
        (fixedOrder (grid n) m.heavy (times (keptRoot m n e keep) (keptRoot m n f keep)) (T.map MergedRootLines.Selector.test)))=
        ∑F : Table n host e.1 f.1 U V,twoRootCoefficient he hf m keep keep F*signedLeaves F (recordVacancy E (demands n host e.1 f.1 U V F)) T (twoRootAxes e f keep keep F) := by
  intro keep U V
  obtain ⟨l,r,t⟩:=side_keys e.1 f.1 keep keep T roots
  have lu (k) (hk : k∈U) : key e.1 k∈merged e.1 f.1 U V:=Finset.mem_union_left _ (Finset.mem_image_of_mem (key e.1) hk)
  have rv (k) (hk : k∈V) : key f.1 k∈merged e.1 f.1 U V:=Finset.mem_union_right _ (Finset.mem_image_of_mem (key f.1) hk)
  have covered (s) (hs : s∈T) : key s.root s.i∈merged e.1 f.1 U V :=by
    rcases t s hs with ⟨eq,hw⟩|⟨eq,hw⟩
    · rw [eq];exact lu _ hw
    · rw [eq];exact rv _ hw
  have own:=index_mem i keep (by simp [keep,keepForced])
  let he:=physicalForcing i z e eOn eHost.1 eHost.2 e.1 f.1 U V (lu i (l i own))
  let hf:=physicalForcing i z f fOn fHost.1 fHost.2 e.1 f.1 U V (rv i (r i own))
  have small:=kept_index_count (R n) (direction (R n) i)
  change (indexes (R n) keep).length≤5 at small
  refine ⟨he,hf,(domain_size e.1 f.1 keep keep T).trans (by omega),
    fun F=>paper_axis_rank e f _ _ F,?_⟩
  exact physical_fixed_roots E m dm e f U V he hf keep keep (fun k h=>lu k (l k h)) (fun k h=>rv k (r k h)) T covered

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
