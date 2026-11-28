import NoFourOnACircleV3_3_HostOrdinaryTableGates
import NoFourOnACircleV3_3_HostForcedRootTable

/-! # Exact fixed-order terms of the two-root moment as physical complete-record leaves -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

def twoRootCoefficient {r n host e f U V} (he : @Forced r n host e.1 f.1 U V e) (hf : Forced n host e.1 f.1 U V f)
    (m : Model) (u v : Direction→Bool) (F : Table n host e.1 f.1 U V) : ℚ :=
  he.prefactor m F*hf.prefactor m F*lineResponse m F e.1 (indexes r u)*lineResponse m F f.1 (indexes r v)

def twoRootAxes {r n host} (e f : Chord) {U V : Finset (Index r)} (u v : Direction→Bool) (F : Table n host e.1 f.1 U V) :=
  tableAxes F e.1 (indexes r u)++tableAxes F f.1 (indexes r v)

/-- This is the Section 5 fixed-order expectation for two reflected
roots in the physical construction. The right side is a finite signed
sum of complete line records and geometric vacancy tests. -/
theorem physical_fixed_roots {c n host} (E : HostPopulation.Construction c n host) (m : Model) (dm : m.dirs=inventory (R n)) (e f : Chord)
    (U V : Finset (Index (R n))) (he : Forced n host e.1 f.1 U V e) (hf : Forced n host e.1 f.1 U V f)
    (u v : Direction→Bool) (left : ∀i∈indexes (R n) u,key e.1 i∈merged e.1 f.1 U V)
    (right : ∀i∈indexes (R n) v,key f.1 i∈merged e.1 f.1 U V)
    (T : List (Selector (R n))) (selected : ∀s∈T,key s.root s.i∈merged e.1 f.1 U V) :
    let P:=times (keptRoot m n e u) (keptRoot m n f v)
    (∑j∈HostTransfer.atoms E,E.population.mass j*eval (HostTransfer.first E j) (HostTransfer.second E j) (fixedOrder (grid n) m.heavy P (T.map MergedRootLines.Selector.test)))=
      ∑F : Table n host e.1 f.1 U V,twoRootCoefficient he hf m u v F*signedLeaves F (recordVacancy E (demands n host e.1 f.1 U V F)) T (twoRootAxes e f u v F) := by
  intro P
  rw [←gated_tests_integral E m dm e.1 f.1 U V T selected (twoRootCoefficient he hf m u v) (twoRootAxes e f u v)]
  apply Finset.sum_congr rfl
  intro j _
  have hist:=HostTransfer.physical_history E m dm j
  dsimp only [P]
  rw [eval_fixed _ _ _ _ hist.first hist.second hist.axes,eval_times,observed_prefactor E m dm he u j,
    observed_prefactor E m dm hf v j,observed_line_product E m dm e.1 f.1 e.1 U V (indexes (R n) u) left j,
    observed_line_product E m dm e.1 f.1 f.1 U V (indexes (R n) v) right j]
  simp only [twoRootCoefficient,twoRootAxes,List.map_append,List.prod_append,List.map_map,Function.comp_def]
  ring

theorem base_axis_count {r n host} (e f : Chord) {U V : Finset (Index r)} (u v : Direction→Bool) (F : Table n host e.1 f.1 U V) :
    (twoRootAxes e f u v F).length≤2*((indexes r u).length+(indexes r v).length) := by
  have slices (x) (D : List (Index r)) : (tableAxes F x D).length≤2*D.length := by
    induction D with
    | nil => simp [tableAxes]
    | cons i D ih =>
      change (axisList x (readLine F x i)++tableAxes F x D).length≤_
      rw [List.length_append,List.length_cons]
      have cap:=axis_length x (readLine F x i)
      omega
  rw [twoRootAxes,List.length_append]
  have a:=slices e.1 (indexes r u);have b:=slices f.1 (indexes r v);omega

theorem kept_index_count (r : ℕ) (b : Direction) : (indexes r (keepForced b)).length≤5 := by
  have count:=kept_count r b
  rw [←index_directions,List.length_map] at count
  exact count

theorem paper_axis_rank {r n host} (e f : Chord) {U V : Finset (Index r)} (b d : Direction) (F : Table n host e.1 f.1 U V) :
    (twoRootAxes e f (keepForced b) (keepForced d) F).length≤20 :=
  (base_axis_count e f _ _ F).trans (by have a:=kept_index_count r b;have t:=kept_index_count r d;omega)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
