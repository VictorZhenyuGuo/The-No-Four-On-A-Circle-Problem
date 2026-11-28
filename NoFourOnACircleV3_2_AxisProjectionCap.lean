import NoFourOnACircleV3_2_MassProjection
/-! # The full projected intensity counts every nonfixed reflected chord -/
namespace NoFourCircle.ThirdLayer.SquareReference
open SpecialRanks AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer FirstSource FirstDirections FirstLineGraph PaperScale
open RootTestGeometry RootTestVariance JointPattern.Grid PaperPattern.Rejection AxisAssignments AxisAssignments.AllLine SpecialProjection
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem chord_projection {c n} (E : Construction c n) (α:0≤E.α ∧ E.α≤1) (β:0≤E.β ∧ E.β≤1)
    (i:SecondGraph.Dir (R n)) (s:ℤ) (e:Key) (eq:point (direction (R n) i)=dir e) :
    let b:=direction (R n) i;let a:=commonAxis i s
    (∑z∈reflectedPairs (grid n) (aligned b) a,partnerDensity E (point b) (point z.1) (point z.2))/(n:ℚ)^2≤projected E a :=by
  intro b a
  let P:=reflectedPairs (grid n) (aligned b) a
  let B (v:Key) (p:Site) (u:GridPoint):=if Pools.axis (dir v) (Pools.polar (dir v) (point p) u)=a then partnerDensity E (dir v) (point p) u else 0
  let L (v:Key) (p:Site):=((lineSites n (dir v) (point p)).map (B v p)).sum
  let G (v:Key):=∑p∈grid n,L v p
  let fourKeys:List Key:=[.row,.column,.rising,.falling]
  have B0 (v p u):0≤B v p u:=by
    unfold B;split
    · exact (mul_nonneg (mul_nonneg α.1 β.1) (grid_kernel_bounds n E.width ..).1).trans (partner_lower E _ _ _ (dir_nonzero v) α β)
    · exact le_rfl
  have LP (v p) (z) (hz:z∈(lineSites n (dir v) (point p)).map (B v p)):0≤z:=by obtain ⟨u,_,rfl⟩:=List.mem_map.mp hz;exact B0 _ _ _
  have L0 (v p):0≤L v p:=List.sum_nonneg (LP v p)
  have same:Set.InjOn Prod.fst (P:Set Chord):=by
    intro x hx y hy xy
    have xx:=((mem_pairs ..).mp hx).2.2.2.2;have yy:=((mem_pairs ..).mp hy).2.2.2.2
    rw [xy] at xx;exact Prod.ext xy (ProbeGraph.opposite_unique (xx.trans yy.symm))
  have sub:P.image Prod.fst⊆grid n:=by intro p hp;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp;exact ((mem_pairs ..).mp hx).1
  have each (z) (hz:z∈P):partnerDensity E (point b) (point z.1) (point z.2)≤L e z.1:=by
    obtain ⟨h1,h2,hne,al,ax⟩:=(mem_pairs ..).mp hz
    have mem:point z.2∈lineSites n (dir e) (point z.1):=List.mem_filter.mpr ⟨grid_point h2,eq ▸ al⟩
    have pr:=(MomentVacancy.pair_character i s (point z.1) (point z.2) (grid_point h1) (grid_point h2)).mpr
      ⟨fun h=>hne ((congrArg loc h).symm),ax⟩
    have pol: Pools.polar (dir e) (point z.1) (point z.2)=s:= eq ▸ (ReflectionCount.pair_mem pr).2.2.2.2
    have key:Pools.axis (dir e) (Pools.polar (dir e) (point z.1) (point z.2))=a:=by rw [pol];exact congrArg (fun t=>Pools.axis t s) eq.symm
    have hit:=List.mem_map_of_mem (f:=B e z.1) mem
    rw [show B e z.1 (point z.2)=partnerDensity E (point b) (point z.1) (point z.2) from by dsimp only [B];rw [if_pos key];exact congrArg (fun d=>partnerDensity E d _ _) eq.symm] at hit
    exact List.single_le_sum (LP e z.1) _ hit
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  change _≤(fourKeys.map G).sum
  calc
    _ ≤ ∑z∈P,L e z.1:=Finset.sum_le_sum each
    _ = ∑p∈P.image Prod.fst,L e p:=(Finset.sum_image (fun _ hx _ hy h=>same hx hy h)).symm
    _ ≤ G e:=Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _=>L0 _ _)
    _ ≤ (fourKeys.map G).sum:=by
      apply List.single_le_sum (fun z hz=>by obtain ⟨u,_,rfl⟩:=List.mem_map.mp hz;exact Finset.sum_nonneg (fun p _=>L0 u p))
      exact List.mem_map_of_mem (f:=G) (by cases e <;> simp [fourKeys])

end
end NoFourCircle.ThirdLayer.SquareReference
