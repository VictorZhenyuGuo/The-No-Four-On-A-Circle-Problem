import NoFourOnACircleV3_2_ThirdPhysical
import NoFourOnACircleV3_2_SingleReadout
import NoFourOnACircleV3_2_OrdinaryCancellation
import NoFourOnACircleV3_2_SquareCosts

namespace NoFourCircle.ThirdGraph
open FirstDirections SecondGraph FirstSource SecondGeometry PaperPattern.Rejection RootTestGeometry
open ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open AxisVacancy PaperScale TwoColourPopulation
open FirstLineGraph
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev physicalGraph {n} (S T : List ThirdLayer.Site) := ThirdGraph.graph (R n) (historyOld (n:=n) S T)
def physicalDegree {c n} (E : Construction c n) (S T : List ThirdLayer.Site) (v : (physicalGraph (n:=n) S T).Vertex) :=
  FractionalClipping.degree (activeBase E S T) (ThirdClipping.inc (physicalGraph S T)) (squareRaw E S T) v

theorem axis_degree {c n} (E : Construction c n) (S T : List ThirdLayer.Site) (h : PopulationTransfer.History n (model E) S T)
    (v : (physicalGraph (n:=n) S T).Vertex) (i : Dir (R n)) (s : ℤ)
    (addr : ((vertexCode (historyOld S T)).symm v).val=.axis i s) :
    physicalDegree E S T v=axisLoad (model E).heavy S T (model E).grid ((model E).raw S T) (axisOfLabel i s) := by
  apply degree_as_grid E S T v (fun z=>requiresAxis (model E).heavy (S++T) z (axisOfLabel i s))
  intro p;rw [incident,addr]
  exact requires (model E) rfl S T h p i s

theorem line_degree {c n} (E : Construction c n) (S T : List ThirdLayer.Site)
    (v : (physicalGraph (n:=n) S T).Vertex) (i : Dir (R n)) (p : FirstLineGraph.Site n)
    (addr : ((vertexCode (historyOld S T)).symm v).val=.line i (FirstLineGraph.intercept (direction (R n) i) p)) :
    physicalDegree E S T v=FractionalClipping.total ((model E).line (direction (R n) i) (coordinates p)) ((model E).actual S T) := by
  let d:=direction (R n) i
  have eq:=degree_as_grid E S T v (fun q=>aligned d (coordinates p) q=true) (by
    intro x;rw [incident,addr];exact (touches_line _ x i _).trans (eq_comm.trans (alignment d p x).symm))
  apply eq.trans
  unfold FractionalClipping.total Model.line
  change _=(((grid n).toList.filter (aligned d (coordinates p))).map ((model E).actual S T)).sum
  generalize (grid n).toList=xs
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases h:aligned d (coordinates p) x <;> simp [h,ih]

theorem private_degree {c n} (E : Construction c n) (S T : List ThirdLayer.Site)
    (v : (physicalGraph (n:=n) S T).Vertex) (i : Dir (R n)) (t : Bool) (p : FirstLineGraph.Site n)
    (addr : ((vertexCode (historyOld S T)).symm v).val=.privateAxis i t p) :
    physicalDegree E S T v≤max 0 (squareRaw E S T p) := by
  let G:=physicalGraph (n:=n) S T
  have only (x : FirstLineGraph.Site n) (mem : v∈G.verticesOf x) : x=p:=by
    have hit:=(incident (historyOld S T) v x).mp mem;rw [addr] at hit
    exact touches_private _ _ _ i t hit
  unfold physicalDegree FractionalClipping.degree FractionalClipping.total
  rw [←List.sum_toFinset _ (active_nodup E S T)]
  calc
    _≤∑x∈(activeBase E S T).toFinset,if x=p then max 0 (squareRaw E S T p) else 0:=by
      apply Finset.sum_le_sum;intro x _
      change (if decide (v∈G.verticesOf x) then squareRaw E S T x else 0)≤_
      by_cases yes : v∈G.verticesOf x
      · have eq:=only x yes;subst x;simp only [yes,decide_true,if_true];exact le_max_right ..
      · simp only [yes,decide_false,Bool.false_eq_true,if_false];split <;> first | exact le_max_left .. | rfl
    _≤_:=by rw [Finset.sum_ite_eq'];split <;> first | rfl | exact le_max_left ..

theorem raw_bounds {c n} (E : Construction c n) (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1)
    (S T : List ThirdLayer.Site) (p : ThirdLayer.Site) (pg : p∈grid n) :
    0≤(model E).actual S T p ∧ (model E).actual S T p≤(2:ℚ)^512*(9*E.H)^4 := by
  refine ⟨?_,(le_abs_self _).trans (square_weight_cap E a b S T p pg)⟩
  unfold Model.actual ThirdLayer.weight;split
  · rfl
  · unfold Model.raw;apply div_nonneg _ (mul_nonneg (by norm_num) (square_G_pos E a b p pg).le)
    generalize (model E).dirs=ds
    induction ds with
    | nil=>norm_num [Nibble.product]
    | cons d ds ih=>exact mul_nonneg (square_response E a b d p _).1 ih

end
end NoFourCircle.ThirdGraph
