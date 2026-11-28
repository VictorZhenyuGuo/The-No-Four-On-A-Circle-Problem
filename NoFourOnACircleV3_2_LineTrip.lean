import NoFourOnACircleV3_2_LineClip

namespace NoFourCircle.SecondGraph
open FirstLineGraph FirstDirections FirstSource RootTestGeometry RootTestVariance AxisAssignments AxisAssignments.AllLine
open JointPattern.Grid OldHistoryClipping SecondMatching
noncomputable section
attribute [local instance] Classical.propDecidable

def emptyFamily {n r : ℕ} (rp : 1≤r) (H : ℚ) (q : Site n) (i : Dir r) : Resources n (dirs r) H :=
  .fixed (lineTestFor rp H q i none)

def occupiedFamily {n r : ℕ} (rp : 1≤r) (H : ℚ) (q : Site n) (i : Dir r) : Resources n (dirs r) H :=
  .partners (label q) (point (direction r i)) (listed i) (fun u=>lineTestFor rp H q i (some u))

theorem line_trips {n r : ℕ} (rp : 1≤r) (old : Finset (Site n)) (o : List GridPoint)
    (image : old.image label=o.toFinset) (legal : compatible n (dirs r).toFinset o.toFinset)
    (q : Site n) (qout : q∉old) (i : Dir r) (H μ σ gap : ℚ) (hp : 2<H)
    (centers : ∀v : Option GridPoint, (∀u,v=some u→u∈lineSites n (point (direction r i)) (label q)) →
      (lineTestFor rp H q i v).center n (dirs r) μ+gap≤(1+σ)*coeff r (slot 0 i)*n)
    (over : (1+σ)*coeff r (slot 0 i)*n<loadAt old H q (slot 0 i)) :
    (emptyFamily rp H q i).trips μ gap o=true ∨ (occupiedFamily rp H q i).trips μ gap o=true := by
  have h:=line_load rp old o image legal q qout i H hp
  cases p : partner old (direction r i) q with
  | none =>
    have low:=(centers none (by simp)).trans ((le_of_lt over).trans (by simpa only [p,Option.map_none] using h))
    exact Or.inl (by simpa [Resources.trips,Resources.probes,emptyFamily,OldHistoryClipping.held] using low)
  | some u =>
    have spec:=partner_spec p
    have seen: label u∈o := List.mem_toFinset.mp (image ▸ Finset.mem_image_of_mem label spec.1)
    have aligned : label u∈lineSites n (point (direction r i)) (label q) := by
      apply List.mem_filter.mpr
      refine ⟨(board_label n _).2 ⟨u,rfl⟩,decide_eq_true ?_⟩
      have h:=spec.2.2
      unfold intercept at h
      dsimp only [parallel,point,label]
      linarith only [h]
    have low:=(centers (some (label u)) (by simpa using aligned)).trans
      ((le_of_lt over).trans (by simpa only [p,Option.map_some] using h))
    right
    apply List.any_eq_true.mpr
    exact ⟨_,List.mem_map.mpr ⟨label u,aligned,rfl⟩, Bool.and_eq_true_iff.mpr
      ⟨by simpa [OldHistoryClipping.held] using seen,decide_eq_true low⟩⟩

end
end NoFourCircle.SecondGraph
