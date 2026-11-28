import NoFourOnACircleV3_3_HostGenericSelectorSlices
import NoFourOnACircleV3_3_HostSingleSlices
import NoFourOnACircleV3_3_HostSingleRoot
import NoFourOnACircleV3_2_SingleSlices

/-! # The single-root selectors and absolute next term in the physical population -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section

export MergedRootLines (rootSelectors single_slots single_selector_size fixed_base_congr)

export HostMergedRootLines (poly_slices)

theorem free_kept_nonnegative {c n host} (E : HostPopulation.Construction c n host) (w : Window E) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (p : Site) (hp : p∈grid n) (ph : point p∈host)
    (S T : List Site) (h : History n (HostTransfer.modelData E).model S T) (b : Direction) : 0≤eval S T (freeKept (HostTransfer.modelData E).model n p b):=by
  let m:=(HostTransfer.modelData E).model
  have pos:=HostThird.model_G_positive (HostTransfer.modelData E) E.window E.positive w.first w.second p ((HostThird.mem_sites _ _).mpr ⟨grid_point hp,ph⟩)
  have lines:=line_nonnegative E w lw S T h p (m.dirs.filter (keepForced b)) (fun _ hd=>(List.mem_filter.mp hd).1)
  simp only [freeKept,eval_times,scalar_eval,eval_singleton_empty]
  split <;> simp_all only [zero_mul,one_mul,mul_zero] <;> positivity

theorem single_slices {c n host} (E : HostPopulation.Construction c n host) (w : Window E) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (p : Site) (hp : p∈grid n) (ph : point p∈host)
    (b : Direction) (v : RootCondition) (k : ℕ) :
    let m:=(HostTransfer.modelData E).model;let J:=rootSelectors (R n) p b;let P:=singleBase m n p b v false
    polyMean E (singlePoly m n p b v k false)=truncatedSlices J k (fixedMean E P) ∧
    polyMean E (singlePoly m n p b v k true)=slice J k (fixedMean E P):=by
  intro m J P
  have slots : J.map MergedRootLines.Selector.test=remainingSlots p (keepForced b) m.dirs:=single_slots p b
  have h:=poly_slices E P (singleBase m n p b v true) J k (by
    intro j
    have hist:=HostTransfer.physical_history E m rfl j
    change eval (HostTransfer.first E j) (HostTransfer.second E j) (times (freeAbs m n p b) (v.seed n b))=
      eval (HostTransfer.first E j) (HostTransfer.second E j) (times (freeKept m n p b) (v.seed n b))
    rw [eval_times,eval_times,free_abs hist,abs_of_nonneg (free_kept_nonnegative E w lw p hp ph _ _ hist b)])
  rw [slots] at h
  exact h

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
