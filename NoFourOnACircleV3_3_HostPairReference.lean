import NoFourOnACircleV3_3_HostSelectorSlices
import NoFourOnACircleV3_3_HostCutoff
import NoFourOnACircleV3_3_HostPaperReferenceBranches
import NoFourOnACircleV3_2_ReflectionTails

/-! # The actual-host pair masses and the exact physical truncation -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation RootTestGeometry
noncomputable section

abbrev referenceSlot {c n host} (E : HostPopulation.Construction c n host) :=
  HostThird.referenceSlot (HostTransfer.modelData E)

def retainedPartner {c n host} (E : HostPopulation.Construction c n host) (d : Direction) (e : Chord) :=
  let m:=(HostTransfer.modelData E).model
  E.α*retainedReference m e.1 (.partner d false e.2) d+E.β*retainedReference m e.1 (.partner d true e.2) d

def remainingMasses {c n host} (E : HostPopulation.Construction c n host) (d : Direction) (e f : Chord) :=
  ((remainingSlots e.1 (keepForced d) (HostTransfer.modelData E).model.dirs++
    remainingSlots f.1 (keepForced d) (HostTransfer.modelData E).model.dirs).map (referenceSlot E))

def pairBase {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (a : Axis) (e f : Chord) :=
  (1-(HostTransfer.modelData E).occupancy a)*retainedPartner E b e*retainedPartner E b f/(n:ℚ)^2

def fullBase {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (a : Axis) (e f : Chord) :=
  (1-(HostTransfer.modelData E).occupancy a)*referenceWeight (HostTransfer.modelData E).model b e*
    referenceWeight (HostTransfer.modelData E).model b f/(n:ℚ)^2

def actualPair {c n host} (E : HostPopulation.Construction c n host) (a : Axis) (e f : Chord) :=
  meanPair (HostTransfer.atoms E) E.population.mass (HostTransfer.first E) (HostTransfer.second E)
    (HostTransfer.modelData E).model a e f

def reflectedSupport {c n host} (E : HostPopulation.Construction c n host) (a : Axis) :=
  reflectedPairs (HostTransfer.modelData E).sites.toFinset (HostTransfer.modelData E).model.heavy a

theorem reflected_grid {c n host} (E : HostPopulation.Construction c n host) (a : Axis) :
    reflectedSupport E a⊆reflectedPairs (grid n) (HostTransfer.modelData E).model.heavy a :=
by
  unfold reflectedSupport
  rw [heavy_eq (HostTransfer.modelData E).model rfl]
  exact HostThird.reflected_subset (HostTransfer.modelData E) a

theorem reflected_host {c n host} (E : HostPopulation.Construction c n host) {a : Axis} {e : Chord}
    (h : e∈reflectedSupport E a) : point e.1∈host ∧ point e.2∈host := by
  obtain ⟨one,two,_⟩:=(mem_pairs ..).mp h
  exact ⟨((HostThird.mem_sites _ _).mp (List.mem_toFinset.mp one)).2,
    ((HostThird.mem_sites _ _).mp (List.mem_toFinset.mp two)).2⟩

theorem partner_sum {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (e : Chord) :
    (∑x : Bool,partnerPart E e b x)=retainedPartner E b e/(n:ℚ):=by
  rw [Fintype.sum_bool]
  simp only [partnerPart,retainedPartner,ite_true,ite_false,Bool.false_eq_true]
  ring

theorem physical_tail_at {c n host} (E : HostPopulation.Construction c n host) (a : Axis) (b : Direction) (k : ℕ) (e f : Chord)
    (he : e∈reflectedSupport E a) (hf : f∈reflectedSupport E a) :
    |actualPair E a e f-polyMean E (cutoffPair (HostTransfer.modelData E).model n b k e f)|≤
      polyMean E (nextPair (HostTransfer.modelData E).model n b k e f) := by
  let m:=(HostTransfer.modelData E).model
  have ht:=HostTransfer.physical_pair_truncation E m rfl a e f (reflected_grid E a he) (reflected_grid E a hf)
    (keepForced b) (keepForced b) (fun d _=>keepForced_full b d) (fun d _=>keepForced_full b d) k
  dsimp only at ht
  rw [←HostTransfer.polynomial_joint_mean] at ht
  apply ht.trans_eq
  apply Finset.sum_congr rfl
  intro j _
  rw [next_absolute (HostTransfer.physical_history E m rfl j) e f (keepForced b) (keepForced b) k]
  rfl

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
