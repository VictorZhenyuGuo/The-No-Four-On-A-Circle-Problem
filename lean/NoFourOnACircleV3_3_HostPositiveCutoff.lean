import NoFourOnACircleV3_3_HostSelectorSlices
import NoFourOnACircleV3_2_SelectorAggregate
import NoFourOnACircleV3_2_MomentDiscrepancies

/-! # Averaged Bonferroni bounds for any nonnegative partial root weight -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section

private theorem interchange_list {ι κ : Type*} (O : Finset ι) (μ : ι→ℚ) (J : List κ) (f : ι→κ→ℚ) :
    (∑j∈O,μ j*(J.map (f j)).sum)=(J.map (fun L=>∑j∈O,μ j*f j L)).sum:=by
  induction J with
  | nil=>simp
  | cons x X ih=>simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih]

theorem positive_cutoff {c n host} (E : HostPopulation.Construction c n host) (P : Poly) (J : List (Selector (R n))) (k : ℕ)
    (pos : ∀j,0≤eval ((HostTransfer.first E) j) ((HostTransfer.second E) j) P) :
    let m:=(HostTransfer.modelData E).model
    let Z:=∑j∈(HostTransfer.atoms E),E.population.mass j*(eval ((HostTransfer.first E) j) ((HostTransfer.second E) j) P*
        noObstructions (grid n) m.heavy ((HostTransfer.first E) j) ((HostTransfer.second E) j) (J.map MergedRootLines.Selector.test))
    |Z-truncatedSlices J k (fixedMean E P)|≤slice J k (fixedMean E P) := by
  intro m Z
  let v j (L : List (Selector (R n))) :=eval ((HostTransfer.first E) j) ((HostTransfer.second E) j)
    (fixedOrder (grid n) m.heavy P (L.map MergedRootLines.Selector.test))
  have row (j : E.population.Ω) :
      |eval ((HostTransfer.first E) j) ((HostTransfer.second E) j) P*noObstructions (grid n) m.heavy ((HostTransfer.first E) j) ((HostTransfer.second E) j) (J.map MergedRootLines.Selector.test)-
        truncatedSlices J k (v j)|≤slice J k (v j):=by
    rw [←trunc_as_slices,←order_as_slices]
    have h:=HostTransfer.physical_history E m rfl j
    apply cutoff_error _ _ _ _ _ _ _ h.first h.second h.axes _ (pos j)
    intro t ht
    obtain ⟨s,_,rfl⟩:=List.mem_map.mp ht
    have dir : s.test.dir∈m.dirs:=List.get_mem ..
    apply obstruction_zero_or_one
    · cases s.test.label <;> simp only [ite_false,ite_true,Bool.false_eq_true] <;> first | exact h.first | exact h.second
    · cases s.test.label <;> simp only [ite_false,ite_true,Bool.false_eq_true] <;> first | exact h.line₁ _ _ dir | exact h.line₂ _ _ dir
  have sum v' : (∑j∈(HostTransfer.atoms E),E.population.mass j*slice J v' (v j))=slice J v' (fixedMean E P):=interchange_list .. 
  have cut : (∑j∈(HostTransfer.atoms E),E.population.mass j*truncatedSlices J k (v j))=truncatedSlices J k (fixedMean E P):=by
    simp only [truncatedSlices,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro u _
    rw [←sum,Finset.mul_sum];apply Finset.sum_congr rfl
    intro j _;ring
  rw [←cut,←sum]
  dsimp only [Z]
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j _
  rw [←mul_sub,abs_mul,abs_of_nonneg (E.population.nonneg j)]
  exact mul_le_mul_of_nonneg_left (row j) (E.population.nonneg j)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
