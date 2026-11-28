import NoFourOnACircleV3_2_ThirdLoads
namespace NoFourCircle.ThirdGraph
open FirstLineGraph FirstDirections SecondGraph ThirdLayer ThirdLayer.SquareReference
open ThirdLayer.PopulationTransfer PaperScale TwoColourPopulation
noncomputable section
attribute [local instance] Classical.propDecidable

theorem shared_physical {n r} (old : Bool→Finset (FirstLineGraph.Site n)) (p q : FirstLineGraph.Site n)
    (apart : (ThirdGraph.graph r old).EdgeDisjoint p q) (v : Resource n r) (here : touches old p v) (there : touches old q v) : False := by
  obtain ⟨x,hx⟩:=here
  let t:=vertexCode old (vertexAt old p x)
  have addr : ((vertexCode old).symm t).val=v:=by dsimp only [t];rw [Equiv.symm_apply_apply];exact hx
  apply apart t ((incident old t p).mpr ⟨x,hx.trans addr.symm⟩)
  rw [incident,addr];exact there

theorem line_disjoint {n r} (old : Bool→Finset (FirstLineGraph.Site n)) (i : Dir r) (p q : FirstLineGraph.Site n)
    (apart : (ThirdGraph.graph r old).EdgeDisjoint p q) :
    aligned (direction r i) (coordinates p) (coordinates q)=false:=by
  apply Bool.eq_false_iff.mpr;intro h
  let c:=FirstLineGraph.intercept (direction r i) p
  exact shared_physical old p q apart (.line i c) ((touches_line ..).mpr rfl)
    ((touches_line ..).mpr ((alignment ..).mp h).symm)

theorem required_disjoint {c n} (E : Construction c n) (S T : List ThirdLayer.Site)
    (history : ThirdLayer.PopulationTransfer.History n (model E) S T) (p q : FirstLineGraph.Site n)
    (apart : (physicalGraph S T).EdgeDisjoint p q) (a : ThirdLayer.Axis)
    (hp : requiresAxis (model E).heavy (S++T) (coordinates p) a) (hq : requiresAxis (model E).heavy (S++T) (coordinates q) a) : False := by
  obtain ⟨u,hu,ne,inc,ax⟩:=hp
  obtain ⟨d,hd,h⟩:=List.any_eq_true.mp inc
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hd
  change direction (R n) i=d at hi;subst d
  have a0 : a=axisOfLabel i (PaperPattern.Rejection.Pools.polar (FirstSource.point (direction (R n) i))
      (FirstSource.point (coordinates p)) (FirstSource.point u)):=by
    refine ax.symm.trans ?_
    obtain ⟨x,rfl⟩:=coords_cover (by
      rcases List.mem_append.mp hu with a|a
      · exact history.first _ a
      · exact history.second _ a)
    funext z;apply propext;exact axis_equation _ p x (SecondGeometry.nz_dir (dir_mem i)) (fun e=>ne (congrArg coordinates e.symm)) ((alignment ..).mp h) z
  have his : requiresAxis (model E).heavy (S++T) (coordinates p) a:=⟨u,hu,ne,List.any_eq_true.mpr ⟨_,List.get_mem ..,h⟩,ax⟩
  rw [a0] at his hq
  exact shared_physical _ p q apart (.axis i _) ((requires _ rfl S T history p i _).mpr his) ((requires _ rfl S T history q i _).mpr hq)

end
end NoFourCircle.ThirdGraph
