import NoFourOnACircleV3_2_SelectorAggregate
import NoFourOnACircleV3_3_HostPairReference
import NoFourOnACircleV3_3_HostGenericSelectorSlices

/-! # Normalized pair and axis errors after summing all original slot subsets -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section
export MergedRootLines (joint_slice_budget formal_slices formal_trunc selector_count reflected_integral_error)

/-- Both sides use exactly the actual indexed selector list. B includes any
retained data and its shared vacancy, and the reference elementary sums are
the original ones appearing in the paper's axis functional. -/
theorem pair_cutoff_budget {c n host} (E : HostPopulation.Construction c n host) (w : Window E) (load : HostThird.LoadWindow (HostTransfer.modelData E)) (e f : Chord)
    (ep : e.1∈grid n) (fp : f.1∈grid n) (eHost : point e.1∈host) (fHost : point f.1∈host) (b : Direction) (k : ℕ) (B : ℚ) (D : ℝ) (D0 : 0≤D)
    (one : let J:=allSelectors (R n) e f b
      let P:=times (keptRoot (HostTransfer.modelData E).model n e (keepForced b)) (keptRoot (HostTransfer.modelData E).model n f (keepForced b))
      ∀T,T.Sublist J→T.length≤k→ MergedRootLines.selectionCount k (SecondGeometry.directions (R n)).card*
        ((|fixedMean E P T-B*(T.map (fun s=>referenceSlot E s.test)).prod|:ℚ):ℝ)≤D) :
    ((|polyMean E (cutoffPair (HostTransfer.modelData E).model n b k e f)-
      B*Bonferroni.alternate (remainingMasses E b e f) k|:ℚ):ℝ)+
    ((|polyMean E (nextPair (HostTransfer.modelData E).model n b k e f)-
      B*Bonferroni.elementary (remainingMasses E b e f) k|:ℚ):ℝ)≤D:=by
  let J:=allSelectors (R n) e f b
  let P:=times (keptRoot (HostTransfer.modelData E).model n e (keepForced b)) (keptRoot (HostTransfer.modelData E).model n f (keepForced b))
  let g (s : Selector (R n)):=referenceSlot E s.test
  have slots : J.map g=remainingMasses E b e f:=by
    have h:=congrArg (List.map (referenceSlot E)) (original_slots e f b (HostTransfer.modelData E).model (r:=R n) rfl)
    simpa only [List.map_map,Function.comp_def] using h
  have obs:=original_pair_slices E w load e f ep fp eHost fHost b k
  have res:=joint_slice_budget J _ k (fixedMean E P) (fun T=>B*(T.map g).prod) D D0 (selector_count (R n) e f b) one
  rw [formal_slices,formal_trunc,slots] at res
  rw [obs.1,obs.2]
  exact res

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
