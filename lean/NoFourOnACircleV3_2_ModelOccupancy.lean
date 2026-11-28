import NoFourOnACircleV3_2_SquareModel
import NoFourOnACircleV3_2_PaperAxisMoment

namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale
open AxisAssignments AxisAssignments.AllLine FirstDirections FirstSource FirstLineGraph SecondGraph
open RootTestGeometry RootTestVariance RowConditional JointPattern.Grid PaperPattern
open scoped BigOperators
noncomputable section

private theorem site_on_grid {n : ℕ} (p : GridPoint) (h : p∈squarePoints n) : loc p∈grid n := by
  obtain ⟨q,rfl⟩:=(board_label n p).1 h
  let z := (finProdFinEquiv.symm q : Fin n × Fin n)
  exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨z.1.val,Finset.mem_range.mpr z.1.isLt,rfl⟩,
    Finset.mem_image.mpr ⟨z.2.val,Finset.mem_range.mpr z.2.isLt,rfl⟩⟩

private def chordsToPoints (e : Chord) : RootPair := (point e.1,point e.2)
private theorem map_inj : Function.Injective chordsToPoints :=
  fun _ _ h=>Prod.ext (point_inj (congrArg Prod.fst h)) (point_inj (congrArg Prod.snd h))

/-- The oriented physical chords in the occupancy model and the ordered
reflection pairs of Section 3 agree bijectively, including at the boundary. -/
theorem physical_pairs {n : ℕ} (i : SecondGraph.Dir (R n)) (s : ℤ) :
    (reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) (commonAxis i s)).image chordsToPoints =
      (pairs n (point (direction (R n) i)) s).toFinset := by
  ext e
  let d:=point (direction (R n) i)
  have dm : d∈dirs (R n) := List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
  constructor
  · intro mem
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp mem
    have a:=(mem_pairs _ _ _ _).mp hg
    exact List.mem_toFinset.mpr ((MomentVacancy.pair_character i s _ _ (grid_point a.1) (grid_point a.2.1)).mpr
      ⟨fun h=>a.2.2.1 (point_inj h.symm),a.2.2.2.2⟩)
  · intro mem
    have h:=ReflectionCount.pair_mem (List.mem_toFinset.mp mem)
    rcases e with ⟨p,q⟩
    have ax:=(MomentVacancy.pair_character i s p q h.1 h.2.1).mp (List.mem_toFinset.mp mem)
    refine Finset.mem_image.mpr ⟨(loc p,loc q),(mem_pairs ..).mpr ⟨site_on_grid p h.1,site_on_grid q h.2.1,
      (fun eq=>ax.1 ((congrArg point eq).symm)),?_,ax.2⟩,rfl⟩
    apply List.any_eq_true.mpr
    refine ⟨d,dm,decide_eq_true ?_⟩
    have z:=h.2.2.2.1
    change parallel d p q
    change parallel d q p at z
    unfold parallel at z ⊢;linarith only [z]

theorem model_occupancy {c n} (E : Construction c n) (i : SecondGraph.Dir (R n)) (s : ℤ) :
    (model E).occupancy (commonAxis i s)=E.α*E.β*MomentVacancy.density n E.H (point (direction (R n) i)) s := by
  let A:=reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) (commonAxis i s)
  let d:=point (direction (R n) i)
  let f:=fun e : RootPair=>kernels n E.H [e.1] [e.2]
  have inj : Set.InjOn chordsToPoints (A:Set Chord) := map_inj.injOn
  have eq (e) (he : e∈A) : trueKernel n E.H e.1 e.2=f (chordsToPoints e) := by
    have pts:=(mem_pairs _ _ _ _).mp he
    have ok:=(singletons_compatible (r:=R n) _ _ (grid_point pts.1) (grid_point pts.2.1) (fun k=>pts.2.2.1 (point_inj k))).2.1
    have one:=RegularDensity.single_column_grid n E.H (SecondGeometry.directions (R n)) [point e.1] (point e.2)
      (fun v=>List.mem_toFinset.mpr (dirs_special E.window.positiveR v)) (by simpa only [List.toFinset_cons,List.toFinset_nil,Finset.insert_empty] using ok)
    simpa [trueKernel,f,chordsToPoints] using one.symm
  have total : (∑e∈A,trueKernel n E.H e.1 e.2) = sumF (pairs n d s) (SecondAxisClipping.own n E.H d) := by
    calc
      _ = ∑e∈A,f (chordsToPoints e) := Finset.sum_congr rfl eq
      _ = ∑u∈A.image chordsToPoints,f u := (Finset.sum_image (fun _ h _ h' e=>inj h h' e)).symm
      _ = _ := by rw [show A.image chordsToPoints=(pairs n d s).toFinset from physical_pairs i s];exact MomentVacancy.total_singletons E.window.positiveR E.H i s
  change (∑e∈A,(E.α/n)*(E.β/n)*trueKernel n E.H e.1 e.2)=_
  rw [←Finset.mul_sum,total]
  unfold MomentVacancy.density
  ring

end
end NoFourCircle.ThirdLayer.SquareReference
