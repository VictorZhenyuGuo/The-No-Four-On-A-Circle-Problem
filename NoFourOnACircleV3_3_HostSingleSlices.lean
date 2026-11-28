import NoFourOnACircleV3_3_HostPairCutoffBudget
import NoFourOnACircleV3_3_HostSingleRoot
import NoFourOnACircleV3_2_SingleSlices

/-! # The single-root selectors and absolute next term in the physical population -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section

export MergedRootLines (rootSelectors single_slots single_selector_size fixed_base_congr)

/-- The integrated physical cutoff and its order-k remainder in any family
of actual indexed selectors. This also applies to two frozen roots. -/
theorem poly_slices {c n host} (E : HostPopulation.Construction c n host) (P Q : Poly) (J : List (Selector (R n))) (k : ℕ)
    (same : ∀j,eval (HostTransfer.first E j) (HostTransfer.second E j) Q=eval (HostTransfer.first E j) (HostTransfer.second E j) P) :
    polyMean E (truncPoly (grid n) (HostTransfer.modelData E).model.heavy P (J.map MergedRootLines.Selector.test) k)=truncatedSlices J k (fixedMean E P) ∧
    polyMean E (orderPoly (grid n) (HostTransfer.modelData E).model.heavy Q (J.map MergedRootLines.Selector.test) k)=slice J k (fixedMean E P):=by
  let m:=(HostTransfer.modelData E).model
  let val (j : E.population.Ω) (L : List (Selector (R n))) :=eval (HostTransfer.first E j) (HostTransfer.second E j) (fixedOrder (grid n) m.heavy P (L.map MergedRootLines.Selector.test))
  have sv v : (∑j∈HostTransfer.atoms E,E.population.mass j*slice J v (val j))=slice J v (fixedMean E P):=interchange _ _ _ _
  constructor
  · unfold polyMean
    simp_rw [trunc_as_slices,truncatedSlices,Finset.mul_sum]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _
    rw [←sv,Finset.mul_sum];apply Finset.sum_congr rfl;intro s _;ring
  · unfold polyMean
    apply Eq.trans _ (sv k)
    apply Finset.sum_congr rfl
    intro j _
    rw [order_as_slices]
    apply congrArg (fun y : ℚ=>E.population.mass j*y)
    apply congrArg (slice J k);funext L
    exact fixed_base_congr _ _ _ _ _ _ (same j) _

theorem free_kept_nonnegative {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (p : Site) (hp : p∈grid n) (ph : point p∈host)
    (S T : List Site) (h : History n (HostTransfer.modelData E).model S T) (b : Direction) : 0≤eval S T (freeKept (HostTransfer.modelData E).model n p b):=by
  let m:=(HostTransfer.modelData E).model
  have pos:=HostThird.model_G_positive (HostTransfer.modelData E) E.window E.positive w.first w.second p ((HostThird.mem_sites _ _).mpr ⟨grid_point hp,ph⟩)
  have lines:=line_nonnegative E w lw S T h p (m.dirs.filter (keepForced b)) (fun _ hd=>(List.mem_filter.mp hd).1)
  simp only [freeKept,eval_times,scalar_eval,eval_singleton_empty]
  split <;> simp_all only [zero_mul,one_mul,mul_zero] <;> positivity

theorem single_slices {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (p : Site) (hp : p∈grid n) (ph : point p∈host)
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
end NoFourCircle.ThirdLayer.HostMergedRootLines
