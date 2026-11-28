import NoFourOnACircleV3_3_HostPhysicalSupport
import NoFourOnACircleV3_2_CutoffLeading

/-! # Actual host histories in the universal root-polynomial identities -/
namespace NoFourCircle.HostTransfer
open ThirdLayer ThirdLayer.PopulationTransfer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots ThirdLayer.FixedOrder
open HostPopulation TwoColourPopulation FirstSource FirstDirections FirstLineGraph PaperScale SecondGeometry SecondGraph
open RootTestGeometry RootTestVariance RowConditional JointPattern.Grid
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def cylinder {c n host} (E : HostPopulation.Construction c n host) :=
  SharedProbe.prob (atoms E) E.population.mass (first E) (second E)

theorem polynomial_joint_mean {c n host} (E : HostPopulation.Construction c n host) (P : Poly) :
    (∑ j ∈ atoms E, E.population.mass j * eval (first E j) (second E j) P) =
      predicted P (cylinder E) := eval_mean _ _ _ _ _

theorem physical_history {c n host} (E : HostPopulation.Construction c n host) (m : Model) (dm : m.dirs=inventory (R n))
    (j : E.population.Ω) :
    History n m ((first E) j) ((second E) j) := by
  have h := (support E j).1
  have mem (d : Direction) (hd : d∈m.dirs) : d∈angleSet n := List.mem_toFinset.mpr (dm ▸ hd)
  refine ⟨first_in_grid E j,second_in_grid E j,?_,
    fun p d hd=>actual_line_unique _ h.2.1 d (mem d hd) p,fun p d hd=>actual_line_unique _ h.2.2.1 d (mem d hd) p⟩
  rw [heavy_eq m dm]
  exact all_axes_unique E j

theorem actual_root_term {c n host} (E : HostPopulation.Construction c n host) (m : Model) (dirsM : m.dirs=inventory (R n))
    (a : Axis)
    (e : Chord) (he : e∈reflectedPairs (grid n) m.heavy a) (j : E.population.Ω) :
    summand m a ((first E) j) ((second E) j) e=eval ((first E) j) ((second E) j) (reflectedRootPoly m n e) := by
  have info:=(mem_pairs _ _ _ _).1 he
  have hist := (support E j).1
  let S:=(first E) j
  let T:=(second E) j
  have gate : requiresAxis m.heavy (S++T) e.1 a ↔ e.2∈S++T := by
    constructor
    · rintro ⟨u,hu,_,_,ax⟩
      exact (ProbeGraph.opposite_unique (ax.trans info.2.2.2.2.symm)) ▸ hu
    · intro h;exact ⟨e.2,h,info.2.2.1.symm,info.2.2.2.1,info.2.2.2.2⟩
  have uniq : ∀b,∀g∈reflectedPairs (grid n) m.heavy b,∀f∈reflectedPairs (grid n) m.heavy b,
      g.1∈S→g.2∈T→f.1∈S→f.2∈T→g=f := by
    rw [heavy_eq m dirsM]
    exact all_axes_unique E j
  have dm (d) (hd : d∈m.dirs) : d∈angleSet n := List.mem_toFinset.mpr (dirsM ▸ hd)
  have eq := actual_as_polynomial m (grid n) e.1 S T (first_in_grid E j)
    (second_in_grid E j) uniq (fun d hd=>actual_line_unique _ hist.2.1 d (dm _ hd) e.1)
    (fun d hd=>actual_line_unique _ hist.2.2.1 d (dm _ hd) e.1)
  change summand m a S T e=eval S T _
  rw [reflectedRootPoly,eval_times,scalar_eval,eval_times,old_eval,eval_times,eval_singleton_empty]
  unfold summand
  by_cases present : e.2∈S++T
  · rw [if_pos (gate.mpr present),if_pos present,one_mul,eq,div_eq_mul_inv,mul_comm]
  · rw [if_neg (fun x=>present (gate.mp x)),if_neg present,zero_mul,mul_zero]


end
end NoFourCircle.HostTransfer
