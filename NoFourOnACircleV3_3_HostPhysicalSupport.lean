import NoFourOnACircleV3_3_HostTransfer
import NoFourOnACircleV3_3_HostThirdModel

/-! # Physical support and reflection uniqueness for the host law -/
namespace NoFourCircle.HostTransfer
open ThirdLayer ThirdLayer.PopulationTransfer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots
open HostPopulation TwoColourPopulation SecondGeometry FirstSource FirstDirections FirstLineGraph PaperScale
open RootTestGeometry RootTestVariance RowConditional JointPattern.Grid
noncomputable section
attribute [local instance] Classical.propDecidable

def modelData {c n host} (E : HostPopulation.Construction c n host) : HostThird.Data :=
  ⟨n,host,E.H,E.α,E.β⟩

theorem support {c n host} (E : HostPopulation.Construction c n host) (k : E.population.Ω) :
    PaperCompatible n (R n) (E.population.outcome k).1.toFinset (E.population.outcome k).2.toFinset ∧
    (E.population.outcome k).1.Nodup ∧ (E.population.outcome k).2.Nodup ∧
    (∀ p ∈ (E.population.outcome k).1, p ∈ host) ∧ (∀ p ∈ (E.population.outcome k).2, p ∈ host) :=
  HostPopulation.joint_support E.window E.positive host E.prior E.H E.σ E.width
    E.minDegree E.maxDegree E.support k

theorem loc_in_grid {n : ℕ} (p : GridPoint) (h : p ∈ squarePoints n) : loc p ∈ grid n := by
  obtain ⟨q,rfl⟩ := (board_label n p).1 h
  let z := (finProdFinEquiv.symm q : Fin n × Fin n)
  exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨z.1.val,Finset.mem_range.mpr z.1.isLt,rfl⟩,
    Finset.mem_image.mpr ⟨z.2.val,Finset.mem_range.mpr z.2.isLt,rfl⟩⟩

theorem first_in_host {c n host} (E : HostPopulation.Construction c n host) (k : E.population.Ω) :
    ∀ p ∈ first E k, p ∈ (modelData E).sites := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  apply (HostThird.mem_sites _ _).mpr
  have sup := support E k
  exact ⟨List.mem_toFinset.mp (sup.1.2.1.1 (List.mem_toFinset.mpr hq)),sup.2.2.2.1 q hq⟩

theorem second_in_host {c n host} (E : HostPopulation.Construction c n host) (k : E.population.Ω) :
    ∀ p ∈ second E k, p ∈ (modelData E).sites := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  apply (HostThird.mem_sites _ _).mpr
  have sup := support E k
  exact ⟨List.mem_toFinset.mp (sup.1.2.2.1.1 (List.mem_toFinset.mpr hq)),sup.2.2.2.2 q hq⟩

theorem first_in_grid {c n host} (E : HostPopulation.Construction c n host) (k : E.population.Ω) :
    ∀ p ∈ first E k, p ∈ grid n := by
  intro p hp
  exact loc_in_grid (point p) ((HostThird.mem_sites _ _).mp (first_in_host E k p hp)).1

theorem second_in_grid {c n host} (E : HostPopulation.Construction c n host) (k : E.population.Ω) :
    ∀ p ∈ second E k, p ∈ grid n := by
  intro p hp
  exact loc_in_grid (point p) ((HostThird.mem_sites _ _).mp (second_in_host E k p hp)).1

theorem all_axes_unique {c n host} (E : HostPopulation.Construction c n host) (j : E.population.Ω) (a : Axis) :
    ∀e∈reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) a,
    ∀f∈reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) a,
      e.1∈(first E) j→e.2∈(second E) j→f.1∈(first E) j→f.2∈(second E) j→e=f := by
  have ok := (support E j).1
  let S := (E.population.outcome j).1
  let T := (E.population.outcome j).2
  let R := reflectedPairs (grid n) (MomentVacancy.heavyB (PaperScale.R n)) a
  have locate {G : List GridPoint} {x : ThirdLayer.Site} (mem : x ∈ G.map loc) : point x ∈ G := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact hp
  have edge (e : Chord) (mem : e∈R) (new : e.2∈(second E) j) : JointPattern.Grid.heavy n (directions (PaperScale.R n)) (point e.2) (point e.1) := by
    have inside:=ok.2.2.1.1 (List.mem_toFinset.mpr (locate new))
    obtain ⟨d,hd,par⟩:=List.any_eq_true.mp ((mem_pairs _ _ _ _).1 mem).2.2.2.1
    refine ⟨inside,d,List.mem_toFinset.mpr hd,?_⟩
    have val:=of_decide_eq_true par
    unfold parallel at val ⊢
    linarith only [val]
  intro e he f hf eo en fo fn'
  have eq : ProbeGraph.axisOf e.2 e.1=ProbeGraph.axisOf f.2 f.1 :=
    (ProbeGraph.axis_symmetric ..).trans (((mem_pairs _ _ _ _).1 he).2.2.2.2.trans
      (((mem_pairs _ _ _ _).1 hf).2.2.2.2.symm.trans (ProbeGraph.axis_symmetric ..)))
  have id:=ok.2.2.2 _ (List.mem_toFinset.mpr (locate en)) _ (List.mem_toFinset.mpr (locate eo))
    _ (List.mem_toFinset.mpr (locate fn')) _ (List.mem_toFinset.mpr (locate fo)) (edge e he en) (edge f hf fn') eq
  exact Prod.ext (point_inj id.2) (point_inj id.1)


end
end NoFourCircle.HostTransfer
