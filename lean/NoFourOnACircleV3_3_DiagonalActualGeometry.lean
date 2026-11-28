import NoFourOnACircleV3_3_DiagonalLabels
import NoFourOnACircleV3_3_DiagonalRawCap

namespace NoFourCircle.DiagonalOverview
open FirstSource FirstLineGraph FirstDirections SecondGraph PaperScale
open ThirdGraph ThirdLayer ThirdLayer.SquareReference ThirdLayer.PopulationTransfer
open ThirdLayer.TwoAxisRoots ThirdLayer.ThirdSpread TwoColourPopulation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

private theorem rising_heavy {r : ℕ} (hr : 1 ≤ r) : ((1:ℤ),1) ∈ heavy r := by
  apply Finset.mem_filter.mpr
  refine ⟨(mem_box ..).mpr ?_,by decide⟩
  simpa [FirstLineGraph.height] using hr

private theorem one_per_image (S : List ThirdLayer.Site)
    (one : ∀ x∈S,∀y∈S,aligned (1,1) x y=true → x=y) :
    OnePerDiagonal (S.toFinset.image point) := by
  intro p hp q hq par
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
  apply congrArg point
  apply one x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
  simpa [RootTestGeometry.parallel,JointPattern.Grid.dir,point,aligned] using par

private theorem matching_one_per {n : ℕ} (S T : List ThirdLayer.Site)
    (N : List (FirstLineGraph.Site n)) (rank : 1 ≤ R n)
    (matching : (physicalGraph S T).IsMatching N) :
    OnePerDiagonal ((N.map FirstLineGraph.coordinates).toFinset.image point) := by
  apply one_per_image
  intro x hx y hy par
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  by_contra eq
  have dir : ((1:ℤ),1) ∈ (inventory (R n)) := Finset.mem_toList.mpr (rising_heavy rank)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp dir
  change direction (R n) i=(1,1) at hi
  have off := line_disjoint (historyOld S T) i a b
    (matching.2 a ha b hb (fun e => eq (congrArg FirstLineGraph.coordinates e)))
  change aligned (direction (R n) i) (FirstLineGraph.coordinates a) (FirstLineGraph.coordinates b)=false at off
  rw [hi,par] at off
  contradiction

private theorem image_resource {n : ℕ} (S T : List ThirdLayer.Site)
    (N : List (FirstLineGraph.Site n)) (rank : 1 ≤ R n)
    (line₁ : ∀ x∈S,∀y∈S,aligned (1,1) x y=true → x=y)
    (line₂ : ∀ x∈T,∀y∈T,aligned (1,1) x y=true → x=y)
    (matching : (physicalGraph S T).IsMatching N)
    (fresh : ∀a∈N,FirstLineGraph.coordinates a ∉ S++T)
    (cap : (S.toFinset∪T.toFinset∪(N.map FirstLineGraph.coordinates).toFinset).card ≤ (5*n-3)/2) :
    (diagonalLabels ((S.toFinset∪T.toFinset∪(N.map FirstLineGraph.coordinates).toFinset).image point)).card +
        2*((S.toFinset∪T.toFinset).image point).card ≤
      (geometricOldChords (S.toFinset.image point) (T.toFinset.image point)).card+5*n := by
  have dis : Disjoint (S.toFinset∪T.toFinset) (N.map FirstLineGraph.coordinates).toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact fresh a ha (by simpa only [Finset.mem_union,List.mem_toFinset,List.mem_append] using hx)
  have imageDis : Disjoint (S.toFinset.image point ∪ T.toFinset.image point)
      ((N.map FirstLineGraph.coordinates).toFinset.image point) := by
    rw [←Finset.image_union,Finset.disjoint_image point_inj]
    exact dis
  have resource := diagonal_label_union_resource (S.toFinset.image point) (T.toFinset.image point)
    ((N.map FirstLineGraph.coordinates).toFinset.image point) (one_per_image S line₁) (one_per_image T line₂)
    (matching_one_per S T N rank matching) imageDis
  simp only [←Finset.image_union,Finset.card_image_of_injective _ point_inj] at resource ⊢
  omega

private theorem point_loc (p : GridPoint) : point (loc p)=p := by cases p; rfl

private theorem image_loc (L : List GridPoint) : (L.map loc).toFinset.image point=L.toFinset := by
  have eq : (L.map loc).toFinset.image point=((L.map loc).map point).toFinset := by
    ext p; simp
  rw [eq]
  simp [List.map_map,Function.comp_def,point_loc]

/-- Per-atom label accounting on the original square third-layer sampler. -/
theorem actual_square_label_resource {c : ℝ} {n : ℕ} (E : Construction c n)
    (w : MomentPaperWindow E)
    (degrees : (n:ℝ)^(98/100:ℝ) ≤ (D₃ n (weightBound E.H) E.σ:ℝ) ∧
      (D₃ n (weightBound E.H) E.σ:ℝ) ≤ 2*n)
    (o : (ThirdGraph.actualUnion E w degrees).Ω) :
    (diagonalLabels (((ThirdGraph.actualUnion E w degrees).outcome o).image point)).card +
      2*((E.population.outcome o.1).1.toFinset∪(E.population.outcome o.1).2.toFinset).card ≤
      (geometricOldChords (E.population.outcome o.1).1.toFinset
        (E.population.outcome o.1).2.toFinset).card+5*n := by
  let X := asExperiment E
  let S := X.first o.1
  let T := X.second o.1
  let N := ((ThirdGraph.physical E w degrees o.1).layer E.window E.positive).outcome o.2
  have supported := (ThirdGraph.physical E w degrees o.1).supported E.window E.positive o.2
  have hist : ThirdLayer.PopulationTransfer.History n (model E) S T :=
    physical_history X (model E) rfl E.support o.1
  have dir : (1,1) ∈ (model E).dirs := Finset.mem_toList.mpr (rising_heavy E.window.positiveR)
  have first x hx y hy (par : aligned (1,1) x y=true) : x=y :=
    hist.line₁ x (1,1) dir x hx (by simp [aligned]) y hy par
  have second x hx y hy (par : aligned (1,1) x y=true) : x=y :=
    hist.line₂ x (1,1) dir x hx (by simp [aligned]) y hy par
  have fresh a (ha : a∈N) : FirstLineGraph.coordinates a∉S++T :=
    (active_support E S T a (supported.2 a ha)).1
  have cap : (S.toFinset∪T.toFinset∪(N.map FirstLineGraph.coordinates).toFinset).card ≤ (5*n-3)/2 :=
    ActualDeletion.actual_union_cap E w degrees o
  have res := image_resource S T N E.window.positiveR first second supported.1 fresh cap
  have se : S.toFinset.image point=(E.population.outcome o.1).1.toFinset := image_loc _
  have te : T.toFinset.image point=(E.population.outcome o.1).2.toFinset := image_loc _
  have oldEq : (S.toFinset∪T.toFinset).image point =
      (E.population.outcome o.1).1.toFinset∪(E.population.outcome o.1).2.toFinset := by
    rw [Finset.image_union,se,te]
  rw [oldEq,se,te] at res
  exact res

/-- The separate host sampler, including the actual logarithmic full-square branch. -/
theorem actual_host_label_resource {c : ℝ} {n : ℕ} {host : Finset GridPoint}
    (E : HostPopulation.Construction c n host)
    (w : HostThird.LoadWindow (HostTransfer.modelData E))
    (degrees : (n:ℝ)^(98/100:ℝ) ≤ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧
      (D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ≤ 2*n)
    (o : (HostDeletion.actualUnion E w degrees).Ω) :
    (diagonalLabels (((HostDeletion.actualUnion E w degrees).outcome o).image point)).card +
      2*((E.population.outcome o.1).1.toFinset∪(E.population.outcome o.1).2.toFinset).card ≤
      (geometricOldChords (E.population.outcome o.1).1.toFinset
        (E.population.outcome o.1).2.toFinset).card+5*n := by
  let S := HostTransfer.first E o.1
  let T := HostTransfer.second E o.1
  let N := ((HostThird.physical E w degrees o.1).layer E.window E.positive).outcome o.2
  have supported := HostThird.actual_support E w degrees o.1 o.2
  have dir : (1,1) ∈ (HostTransfer.modelData E).model.dirs :=
    Finset.mem_toList.mpr (rising_heavy E.window.positiveR)
  have first x hx y hy (par : aligned (1,1) x y=true) : x=y :=
    supported.old.line₁ x (1,1) dir x hx (by simp [aligned]) y hy par
  have second x hx y hy (par : aligned (1,1) x y=true) : x=y :=
    supported.old.line₂ x (1,1) dir x hx (by simp [aligned]) y hy par
  have fresh a (ha : a∈N) : FirstLineGraph.coordinates a∉S++T :=
    (HostThird.graph_base_support (HostTransfer.modelData E) S T a (supported.active a ha)).1
  have cap : (S.toFinset∪T.toFinset∪(N.map FirstLineGraph.coordinates).toFinset).card ≤ (5*n-3)/2 :=
    HostDeletion.actual_union_cap E w degrees o
  have res := image_resource S T N E.window.positiveR first second supported.matching fresh cap
  have se : S.toFinset.image point=(E.population.outcome o.1).1.toFinset := image_loc _
  have te : T.toFinset.image point=(E.population.outcome o.1).2.toFinset := image_loc _
  have oldEq : (S.toFinset∪T.toFinset).image point =
      (E.population.outcome o.1).1.toFinset∪(E.population.outcome o.1).2.toFinset := by
    rw [Finset.image_union,se,te]
  rw [oldEq,se,te] at res
  exact res

end
end NoFourCircle.DiagonalOverview
