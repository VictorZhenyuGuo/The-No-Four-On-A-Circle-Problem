import NoFourOnACircleV3_2_CollinearClassification
import NoFourOnACircleV3_2_TrapezoidClassification
import NoFourOnACircleV3_2_LightLineSpread
import NoFourOnACircleV3_3_HostHeavyBases
import NoFourOnACircleV3_3_HostUnionGeometry
import NoFourOnACircleV3_3_HostPopulationAlteration
import NoFourOnACircleV3_2_ActualObstructions

/-! # A deterministic cover for every output of the three-stage square sampler -/
namespace NoFourCircle.HostDeletion
open SquareDeletion ThirdLayer ThirdLayer.ThirdSpread ThirdLayer.SquareReference ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open ThirdGraph FirstLineGraph FirstDirections FirstSource PaperScale TwoColourPopulation ThirdGraph
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable

variable {c : ℝ} {n : ℕ} {host : Finset GridPoint} (E : HostPopulation.Construction c n host) (w : HostThird.LoadWindow (HostTransfer.modelData E))
  (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n)

theorem restricted_cover (o : (actualUnion E w degrees).Ω) (Z : Finset ThirdLayer.Site)
    (four : Z.card=4) (sub : Z⊆(actualUnion E w degrees).outcome o) (bad : straight Z ∨ hasBases n Z) :
    Z∈ordinaryFamily n (R n) ∪ exceptionalShapes n (R n):=by
  let Y:=(actualUnion E w degrees).outcome o
  have hg : Z∈boardFours n:=Finset.mem_powersetCard.mpr ⟨sub.trans (union_board E w degrees o),four⟩
  have regular (m : Z∈lightLines n (R n) ∪ lightShapes n (R n)) (h : nonSpecial Z) :
      Z∈ordinaryFamily n (R n) ∪ exceptionalShapes n (R n):=
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,h⟩)
  rcases bad with line|shape
  · rcases straight_classify E.window.positiveR Z hg line with heavy|light
    · obtain ⟨d,hd,x,wh⟩:=heavy
      have small := union_heavy_line E w degrees o d x hd
      have bound : Z.card≤(Y.filter (fun z=>aligned d x z)).card:=Finset.card_le_card (fun z hz=>Finset.mem_filter.mpr ⟨sub hz,wh z hz⟩)
      exact False.elim ((by omega : ¬Z.card≤3) (bound.trans small))
    · exact regular (Finset.mem_union_left _ light) (light_line_safe E.window.positiveR Z light)
  · obtain ⟨⟨x,z⟩,eq,a,b,cop,trap⟩:=shape
    by_cases low : LightTrapezoid.height a b≤R n
    · obtain ⟨nb,nc,hy,hv,axis,first,last⟩:=heavy_bases E (eq ▸ four) a b cop low trap
      have pt (v) (hv:v∈shapeKey (x,z)) : v∈Y:=sub (eq ▸ hv)
      have impossible:=union_heavy_axis E w degrees o x z.q z.r z.s (pt _ (by simp [shapeKey]))
         (pt _ (by simp [shapeKey])) (pt _ (by simp [shapeKey])) (pt _ (by simp [shapeKey])) nb nc hy hv axis
      exact False.elim (impossible.elim (fun v=>first v.1) (fun v=>last v.1))
    · have inc : Z∈lightShapes n (R n):=Finset.mem_filter.mpr ⟨hg,(x,z),eq,a,b,cop,lt_of_not_ge low,trap⟩
      by_cases safe : nonSpecial Z
      · exact regular (Finset.mem_union_right _ inc) safe
      · exact Finset.mem_union_right _ (light_crossing E.window.positiveR Z inc safe)

theorem actual_cover : cover (actualUnion E w degrees) (obstructions n (R n)):=by
  intro o p q r s dist det sub
  let Z:=fourSites p q r s
  have four : Z.card=4:=distinct_card dist
  rcases ((forbidden_iff_geometry p q r s).mp ⟨dist,det⟩).2 with line|circle
  · exact Finset.mem_union_left _ (restricted_cover E w degrees o Z four sub (Or.inl (collinear_straight line)))
  · by_cases base : hasBases n Z
    · exact Finset.mem_union_left _ (restricted_cover E w degrees o Z four sub (Or.inr base))
    · have hg : Z∈boardFours n:=Finset.mem_powersetCard.mpr ⟨sub.trans (union_board E w degrees o),four⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg,⟨p,q,r,s,circle,rfl⟩,base⟩)

def actualExperiment:=SquareDeletion.experiment (n:=n) (actualUnion E w degrees) (obstructions n (R n)) (actual_cover E w degrees)

theorem actual_size :
    Alteration.expectedSize (actualExperiment E w degrees).trials=(actualUnion E w degrees).average (fun Y=>(Y.card:ℚ)):=
  size_mean (actualUnion E w degrees) _ _ (union_board E w degrees)


def actualHostExperiment (B : List GridPoint) (sub : B.Sublist (squarePoints n)) (same : host=B.toFinset) :
    Alteration.FiniteExperiment B :=
  hostExperiment B sub (actualUnion E w degrees) (obstructions n (R n)) (actual_cover E w degrees)
    (fun o p hp=>List.mem_toFinset.mp (same ▸ union_host E w degrees o p hp))

theorem actual_host_score (B : List GridPoint) (sub : B.Sublist (squarePoints n)) (same : host=B.toFinset) :
    (actualUnion E w degrees).average (fun S=>(S.card:ℚ))-
      Alteration.expectedObstructions (actualExperiment E w degrees).trials≤(hostMaximum B:ℚ) := by
  have score:=Alteration.finite_experiment_bound (actualHostExperiment E w degrees B sub same)
  change Alteration.expectedSize (actualExperiment E w degrees).trials-_
    ≤(hostMaximum B:ℚ) at score
  rw [actual_size] at score
  exact score

end
end NoFourCircle.HostDeletion
