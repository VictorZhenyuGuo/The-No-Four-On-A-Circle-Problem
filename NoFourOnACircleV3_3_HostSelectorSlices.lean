import NoFourOnACircleV3_2_OriginalSelectors
import NoFourOnACircleV3_3_HostPaperChargedTables
import NoFourOnACircleV3_3_HostThirdLoadCompensation
import NoFourOnACircleV3_3_HostHistory
import NoFourOnACircleV3_2_SelectorSlices
import NoFourOnACircleV3_2_OrdinaryCancellation
import Mathlib.Data.List.Sublists

/-! # The indexed fixed-order slices of the actual Bonferroni polynomials -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section

export MergedRootLines (slice truncatedSlices order_as_slices trunc_as_slices interchange allSelectors original_slots)

theorem line_nonnegative {c n host} (E : HostPopulation.Construction c n host) (_w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E)) (S T : List Site)
    (h : History n (HostTransfer.modelData E).model S T) (p : Site) (D : List Direction) (on : ∀d∈D,d∈(HostTransfer.modelData E).model.dirs) :
    0≤eval S T (lineProduct (HostTransfer.modelData E).model (grid n) p D):=by
  let m:=(HostTransfer.modelData E).model
  have ln (D : List Direction) (on : ∀d∈D,d∈m.dirs) : 0≤eval S T (lineProduct m (grid n) p D):=by
    induction D with
    | nil=>simp [lineProduct,scalar_eval]
    | cons d D ih=>
      have hd:=on _ List.mem_cons_self
      change 0≤eval S T (times _ (lineProduct m (grid n) p D))
      rw [eval_times,eval_full_line _ _ d p _ _ _ h.first h.second (h.line₁ p d hd) (h.line₂ p d hd) h.axes]
      apply mul_nonneg _ (ih (fun v hv=>on v (List.mem_cons_of_mem d hv)))
      apply mul_nonneg (HostThird.response_cap (HostTransfer.modelData E) load ..).1
      have gates (A : List Axis) : 0≤(A.map (vacancy m.heavy S T)).prod:=by
        induction A with
        | nil=>simp
        | cons a A ih=>apply mul_nonneg _ ih;unfold vacancy;split <;> norm_num
      apply gates
  exact ln D on

private theorem kept_nonnegative {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E)) (S T : List Site)
    (h : History n (HostTransfer.modelData E).model S T) (e : Chord) (hp : e.1∈grid n) (hHost : point e.1∈host) (u : Direction→Bool) :
    0≤eval S T (keptRoot (HostTransfer.modelData E).model n e u):=by
  let m:=(HostTransfer.modelData E).model
  have pos:=HostThird.model_G_positive (HostTransfer.modelData E) E.window E.positive w.first w.second e.1 ((HostThird.mem_sites _ _).mpr ⟨grid_point hp,hHost⟩)
  have lp:=line_nonnegative E w load S T h e.1 (m.dirs.filter u) (fun _ hd=>(List.mem_filter.mp hd).1)
  simp only [keptRoot,eval_times,scalar_eval,old_eval,eval_singleton_empty]
  split <;> split <;> simp_all only [zero_mul,one_mul] <;> positivity

def fixedMean {c n host} (E : HostPopulation.Construction c n host) (P : Poly) (T : List (Selector (R n))) : ℚ :=
  ∑j∈HostTransfer.atoms E,E.population.mass j*eval (HostTransfer.first E j) (HostTransfer.second E j) (fixedOrder (grid n) (HostTransfer.modelData E).model.heavy P (T.map MergedRootLines.Selector.test))

def polyMean {c n host} (E : HostPopulation.Construction c n host) (P : Poly) : ℚ :=
  ∑j∈HostTransfer.atoms E,E.population.mass j*eval (HostTransfer.first E j) (HostTransfer.second E j) P

/-- The next term uses the actual absolute-root polynomial from Section 5.
Every realization has nonnegative physical weights, so its fixed-order
readout agrees exactly with the original positive root readout. -/
theorem original_pair_slices {c n host} (E : HostPopulation.Construction c n host) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E)) (e f : Chord)
    (ep : e.1∈grid n) (fp : f.1∈grid n) (eHost : point e.1∈host) (fHost : point f.1∈host) (b : Direction) (k : ℕ) :
    let m:=(HostTransfer.modelData E).model;let keep:=keepForced b;let J:=allSelectors (R n) e f b
    let P:=times (keptRoot m n e keep) (keptRoot m n f keep)
    polyMean E (cutoffPair m n b k e f)=truncatedSlices J k (fixedMean E P) ∧
    polyMean E (nextPair m n b k e f)=slice J k (fixedMean E P) :=by
  intro m keep J P
  let Q:=times (absoluteRoot m n e keep) (absoluteRoot m n f keep)
  have slots:=original_slots e f b m (r:=R n) rfl
  let val (j : E.population.Ω) (L : List (Selector (R n))) :=eval (HostTransfer.first E j) (HostTransfer.second E j) (fixedOrder (grid n) m.heavy P (L.map MergedRootLines.Selector.test))
  have sv v : (∑j∈HostTransfer.atoms E,E.population.mass j*slice J v (val j))=slice J v (fixedMean E P):=interchange _ _ _ _
  have absEq (j : E.population.Ω) (L : List (Selector (R n))) : eval (HostTransfer.first E j) (HostTransfer.second E j)
      (fixedOrder (grid n) m.heavy Q (L.map MergedRootLines.Selector.test))=val j L:=by
    have hist:=HostTransfer.physical_history E m rfl j
    induction L with
    | nil=>
      have he : 0≤eval (HostTransfer.first E j) (HostTransfer.second E j) (keptRoot m n e keep):=kept_nonnegative E w load _ _ hist e ep eHost keep
      have hf : 0≤eval (HostTransfer.first E j) (HostTransfer.second E j) (keptRoot m n f keep):=kept_nonnegative E w load _ _ hist f fp fHost keep
      simp only [Q,val,P,List.map_nil,fixedOrder,List.foldr_nil,eval_times,absolute_root_eval hist,abs_of_nonneg he,abs_of_nonneg hf]
    | cons t L ih=>
      change eval _ _ (times _ (fixedOrder _ _ Q _))=eval _ _ (times _ (fixedOrder _ _ P _))
      rw [eval_times,eval_times,ih]
  constructor
  · change (∑j∈HostTransfer.atoms E,E.population.mass j*eval _ _ (truncPoly _ _ P _ k))=_
    rw [←slots]
    simp_rw [trunc_as_slices,truncatedSlices,Finset.mul_sum]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro v _
    rw [←sv]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;ring
  · change (∑j∈HostTransfer.atoms E,E.population.mass j*eval _ _ (orderPoly _ _ Q _ k))=_
    rw [←slots]
    apply Eq.trans _ (sv k)
    apply Finset.sum_congr rfl
    intro j _
    rw [order_as_slices]
    exact congrArg (fun z : ℚ=>E.population.mass j*z) (congrArg (slice J k) (funext (absEq j)))

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
