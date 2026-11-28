import NoFourOnACircleV3_3_HostRootTableIntegral
import NoFourOnACircleV3_3_HostReadLine
import NoFourOnACircleV3_3_HostHistory
import NoFourOnACircleV3_2_OrdinaryTableGates

/-! # An arbitrary fixed list of positive ordinary tests on the same two-root table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Selector := MergedRootLines.Selector

def selectedAxes {r n host p q U V} (F : @Table r n host p q U V) (s : Selector r) :=
  let mark:=unpackRecord (readLine F s.root s.i)
  ((if s.label then mark.2 else mark.1).toList.filter (fun x=>decide (x≠s.root))).map (ProbeGraph.axisOf s.root)

theorem selected_length {r n host p q U V} (F : @Table r n host p q U V) (s : Selector r) : (selectedAxes F s).length≤1 := by
  unfold selectedAxes
  rw [List.length_map]
  apply (List.length_filter_le ..).trans
  cases (if s.label=true then (unpackRecord (readLine F s.root s.i)).2 else (unpackRecord (readLine F s.root s.i)).1) <;> simp

theorem selected_obstruction {c n host} (E : HostPopulation.Construction c n host) (m : Model) (dm : m.dirs=inventory (R n))
    (p q : Site) (U V : Finset (Index (R n))) (s : Selector (R n)) (hs : key s.root s.i∈merged p q U V) (j : E.population.Ω) :
    let F:=physicalTable E p q U V j
    obstruction (grid n) m.heavy (HostTransfer.first E j) (HostTransfer.second E j) s.test=
      1-((selectedAxes F s).map (vacancy (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j))).prod := by
  intro F
  have hist:=HostTransfer.physical_history E m dm j
  have dir : direction (R n) s.i∈m.dirs:=dm ▸ List.get_mem ..
  have test:=one_slot_obstruction (grid n) m.heavy (HostTransfer.first E j) (HostTransfer.second E j) s.test
    (by cases hs:s.label <;> simp only [MergedRootLines.Selector.test,hs,Bool.false_eq_true,ite_false,ite_true] <;> first | exact hist.first | exact hist.second)
    (by cases hs:s.label <;> simp only [MergedRootLines.Selector.test,hs,Bool.false_eq_true,ite_false,ite_true] <;> first | exact hist.line₁ _ _ dir | exact hist.line₂ _ _ dir)
  have record : readLine F s.root s.i=actualRecord (direction (R n) s.i) s.root (HostTransfer.first E j) (HostTransfer.second E j) := by
    rw [readLine,dif_pos hs];exact observed_table_record E p q s.root U V s.i hs j
  have unpack : unpackRecord (actualRecord (direction (R n) s.i) s.root (HostTransfer.first E j) (HostTransfer.second E j))=
      ((HostTransfer.first E j).find? (aligned (direction (R n) s.i) s.root),(HostTransfer.second E j).find? (aligned (direction (R n) s.i) s.root)) := by
    unfold actualRecord;cases (HostTransfer.first E j).find? _ <;> cases (HostTransfer.second E j).find? _ <;> rfl
  rw [selectedAxes,record,unpack,←heavy_eq m dm]
  cases h:s.label <;>
    simp only [MergedRootLines.Selector.test,h,Bool.false_eq_true,ite_false,ite_true,slotVac,List.map_map,Function.comp_def] at test ⊢ <;> linarith

/-- Inclusion-exclusion over positions. Repeated selectors may arise
from two roots. Leaf axes are deduplicated while position multiplicities
and their original signs are preserved. -/
def signedLeaves {r n host p q U V} (F : @Table r n host p q U V) (evalLeaf : Finset Axis→ℚ) : List (Selector r)→List Axis→ℚ
  | [],A=>evalLeaf A.toFinset
  | s::T,A=>signedLeaves F evalLeaf T A-signedLeaves F evalLeaf T (A++selectedAxes F s)

/-- Each leaf contributes at most one extra vacancy per selected
positive ordinary test. -/
theorem signed_leaf_bound {r n host p q U V} (F : @Table r n host p q U V) (f : Finset Axis→ℚ) (T : List (Selector r)) (A : List Axis)
    (B : ℚ) (h : ∀axes : Finset Axis,axes.card≤A.length+T.length→|f axes|≤B) :
    |signedLeaves F f T A|≤2^T.length*B := by
  induction T generalizing A with
  | nil => exact (h A.toFinset (by simpa using List.toFinset_card_le A)).trans (by simp)
  | cons s T ih =>
    have small:=selected_length F s
    have l:=ih A (fun axes ha=>h axes (by simp only [List.length_cons];omega))
    have t:=ih (A++selectedAxes F s) (fun axes ha=>h axes (by simp only [List.length_append] at ha;simp only [List.length_cons];omega))
    rw [signedLeaves,sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg,List.length_cons,pow_succ];linarith

/-- Exact physical comparison for arbitrary two-root signed coefficients
and any fixed positive ordinary tests. Only recordVacancy occurs at the
leaves of the expansion, with at most 2^|T| signed leaves. -/
theorem gated_tests_integral {c n host} (E : HostPopulation.Construction c n host) (m : Model) (dm : m.dirs=inventory (R n))
    (p q : Site) (U V : Finset (Index (R n))) (T : List (Selector (R n)))
    (covered : ∀s∈T,key s.root s.i∈merged p q U V)
    (weight : Table n host p q U V→ℚ) (A : Table n host p q U V→List Axis) :
    let actual:=physicalTable E p q U V
    (∑j∈(HostTransfer.atoms E),E.population.mass j*weight (actual j)*((A (actual j)).map (vacancy (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j))).prod*
      (T.map (fun s=>obstruction (grid n) m.heavy (HostTransfer.first E j) (HostTransfer.second E j) s.test)).prod)=
      ∑F : Table n host p q U V,weight F*signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F) := by
  intro actual
  induction T generalizing A with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one,signedLeaves]
    rw [←table_expectation E p q U V weight (fun F=>(A F).toFinset)]
    apply Finset.sum_congr rfl;intro j _
    congr 1
    simpa using MergedRootLines.deduplicate_axes (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j) (A (actual j)) []
  | cons s T ih =>
    have keep:=fun u hu=>covered u (List.mem_cons_of_mem s hu)
    simp only [signedLeaves,mul_sub,Finset.sum_sub_distrib]
    rw [←ih keep A,←ih keep (fun F=>A F++selectedAxes F s),←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro j _
    rw [List.map_cons,List.prod_cons,selected_obstruction E m dm p q U V s (covered s List.mem_cons_self) j]
    simp only [List.map_append,List.prod_append]
    ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
