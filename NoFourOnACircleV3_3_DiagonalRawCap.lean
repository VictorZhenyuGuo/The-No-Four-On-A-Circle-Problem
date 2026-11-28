import NoFourOnACircleV3_3_UnionCap
import NoFourOnACircleV3_3_HostUnionGeometry

namespace NoFourCircle.HostDeletion
open ThirdLayer ThirdLayer.SquareReference ThirdLayer.PopulationTransfer ThirdLayer.TwoAxisRoots
open ThirdGraph TwoColourPopulation PaperScale FirstDirections FirstSource
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The same raw horizontal resource cap holds for every arbitrary-host atom,
including the full-square logarithmic sampler, before alteration. -/
theorem actual_union_cap {c : ℝ} {n : ℕ} {host : Finset GridPoint}
    (E : HostPopulation.Construction c n host)
    (w : HostThird.LoadWindow (HostTransfer.modelData E))
    (degrees : (n:ℝ)^(98/100:ℝ) ≤ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧
      (D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ≤ 2*n)
    (o : (actualUnion E w degrees).Ω) :
    ((actualUnion E w degrees).outcome o).card ≤ (5*n-3)/2 := by
  let Y := (actualUnion E w degrees).outcome o
  have horiz : ((1:ℤ),0) ∈ FirstDirections.heavy (R n) := by
    apply Finset.mem_filter.mpr
    refine ⟨(mem_box ..).mpr ?_,by decide⟩
    simpa [FirstLineGraph.height] using E.window.positiveR
  apply ActualDeletion.finite_raw_cap Y (union_board E w degrees o)
  · intro y
    simpa only [ThirdLayer.aligned,one_mul,zero_mul,sub_zero,sub_eq_zero,decide_eq_true_eq]
      using union_heavy_line E w degrees o (1,0) (0,y) horiz
  · intro x hx y hy z hz t ht nx nz xy zt eq
    have heavy {a b : ThirdLayer.Site} (ab : a.2=b.2) :
        (HostTransfer.modelData E).model.heavy a b=true := by
      apply List.any_eq_true.mpr
      refine ⟨(1,0),Finset.mem_toList.mpr horiz,?_⟩
      simp [ThirdLayer.aligned,ab]
    exact union_heavy_axis E w degrees o x y z t hx hy hz ht nx nz (heavy xy) (heavy zt) eq

end
end NoFourCircle.HostDeletion
