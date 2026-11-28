import NoFourOnACircleV3_2_ThirdIncidence
import NoFourOnACircleV3_2_ThirdClip
import NoFourOnACircleV3_2_SquareModel
import NoFourOnACircleV3_2_CutoffMoment

namespace NoFourCircle.ThirdGraph
open FirstDirections SecondGraph FirstSource SecondGeometry PaperPattern.Rejection RootTestGeometry
open ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open AxisVacancy PaperScale SecondMatching ThirdLayer.FixedOrder
open FirstLineGraph
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 750000

def historyOld {n : ℕ} (S T : List ThirdLayer.Site) (tag : Bool) : Finset (FirstLineGraph.Site n) :=
  Finset.univ.filter (fun p=>coordinates p ∈ if tag then T else S)

@[simp] theorem old_iff {n} (S T : List ThirdLayer.Site) (tag : Bool) (p : FirstLineGraph.Site n) :
    p∈historyOld S T tag ↔ coordinates p∈(if tag then T else S):=by simp [historyOld]

theorem alignment {n} (d : ℤ×ℤ) (p q : FirstLineGraph.Site n) :
    aligned d (coordinates p) (coordinates q)=true ↔ FirstLineGraph.intercept d p=FirstLineGraph.intercept d q := by
  simp only [aligned,decide_eq_true_eq,FirstLineGraph.intercept];constructor <;> intro h <;> linarith only [h]

theorem requires {n} (m : Model) (dm : m.dirs=inventory (R n)) (S T : List ThirdLayer.Site)
    (hist : ThirdLayer.PopulationTransfer.History n m S T) (p : FirstLineGraph.Site n) (d : Dir (R n)) (c : ℤ) :
    touches (historyOld S T) p (.axis d c) ↔ requiresAxis m.heavy (S++T) (coordinates p) (axisOfLabel d c) := by
  have inside : direction (R n) d∈m.dirs:=dm ▸List.get_mem .. 
  constructor
  · intro h
    obtain ⟨t,u,part,pol⟩:=(touches_axis _ p d c).mp h
    have sp:=partner_spec part
    have hu:=(old_iff S T t u).mp sp.1
    refine ⟨coordinates u,?_,fun e=>sp.2.1 (coordinates_injective n e),?_,?_⟩
    · cases t with
      | false => exact List.mem_append_left _ hu
      | true => exact List.mem_append_right _ hu
    · exact List.any_eq_true.mpr ⟨_,inside,(alignment ..).mpr sp.2.2.symm⟩
    · funext z;apply propext;rw [axis_equation _ p u (nz_dir (dir_mem d)) sp.2.1.symm sp.2.2.symm,pol];rfl
  · rintro ⟨x,mem,ne,_,axis⟩
    obtain ⟨t,ht⟩ : ∃t:Bool,x∈(if t then T else S):=by
      rcases List.mem_append.mp mem with hx|hx
      · exact ⟨false,hx⟩
      · exact ⟨true,hx⟩
    have board : x∈grid n:=by cases t with | false=>exact hist.first _ ht | true=>exact hist.second _ ht
    obtain ⟨u,rfl⟩:=coords_cover board
    have diff : u≠p:=fun h=>ne (congrArg coordinates h)
    have par:=SecondGeometry.normal_align (p:=label p) (u:=label u) axis
    have al : FirstLineGraph.intercept (direction (R n) d) u=FirstLineGraph.intercept (direction (R n) d) p:=by
      dsimp [parallel,FirstLineGraph.intercept,point,label] at par ⊢;linarith only [par]
    have uniq (y : FirstLineGraph.Site n) (hy : y∈historyOld S T t) (z : FirstLineGraph.Site n) (hz : z∈historyOld S T t)
        (eq : FirstLineGraph.intercept (direction (R n) d) y=FirstLineGraph.intercept (direction (R n) d) z) : y=z:=by
      apply coordinates_injective n
      have yy:=(old_iff S T t y).mp hy;have zz:=(old_iff S T t z).mp hz
      cases t with
      | false => exact hist.line₁ (coordinates y) _ inside _ yy ((alignment ..).mpr rfl) _ zz ((alignment ..).mpr eq)
      | true => exact hist.line₂ (coordinates y) _ inside _ yy ((alignment ..).mpr rfl) _ zz ((alignment ..).mpr eq)
    have on:=ProbeGraph.midpoint_on_axis (coordinates p) (coordinates u)
    rw [axis] at on
    exact (touches_axis _ p d c).mpr ⟨t,u,partner_eq _ _ p u ((old_iff ..).mpr ht) diff al uniq,on⟩

def squareRaw {c n} (E : TwoColourPopulation.Construction c n) (S T : List ThirdLayer.Site) (p : FirstLineGraph.Site n) :=
  (model E).actual S T (coordinates p)
def activeBase {c n} (E : TwoColourPopulation.Construction c n) (S T : List ThirdLayer.Site) :=
  (List.finRange (n*n)).filter (fun p=>decide (squareRaw E S T p≠0))

theorem active_nodup {c n} (E : TwoColourPopulation.Construction c n) (S T : List ThirdLayer.Site) :
    (activeBase E S T).Nodup:=(List.nodup_finRange _).filter _

theorem active_support {c n} (E : TwoColourPopulation.Construction c n) (S T : List ThirdLayer.Site) (p : FirstLineGraph.Site n)
    (hit : p∈activeBase E S T) : coordinates p∉S++T ∧
      ∀a,requiresAxis (model E).heavy (S++T) (coordinates p) a→¬occupied (model E).heavy S T a:=by
  have nz:=of_decide_eq_true (List.mem_filter.mp hit).2
  unfold squareRaw Model.actual ThirdLayer.weight at nz;split at nz
  · contradiction
  · grind

theorem square_coords_mem {n} (p : FirstLineGraph.Site n) : coordinates p∈grid n:=by
  let v := (finProdFinEquiv.symm p : Fin n × Fin n)
  exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨v.1.val,Finset.mem_range.mpr v.1.isLt,rfl⟩,
    Finset.mem_image.mpr ⟨v.2.val,Finset.mem_range.mpr v.2.isLt,rfl⟩⟩

theorem degree_as_grid {c n} (E : TwoColourPopulation.Construction c n) (S T : List ThirdLayer.Site)
    (v : (ThirdGraph.graph (R n) (historyOld (n:=n) S T)).Vertex) (gate : ThirdLayer.Site→Prop)
    (eq : ∀p : FirstLineGraph.Site n,v∈(ThirdGraph.graph (R n) (historyOld S T)).verticesOf p ↔ gate (coordinates p)) :
    FractionalClipping.degree (activeBase E S T) (ThirdClipping.inc (ThirdGraph.graph (R n) (historyOld S T))) (squareRaw E S T) v=
      FractionalClipping.total (grid n).toList (fun z=>if gate z then (model E).actual S T z else 0) := by
  let f:=fun x : ThirdLayer.Site=>if gate x then (model E).actual S T x else 0
  let B:=activeBase E S T;let G:=ThirdGraph.graph (R n) (historyOld (n:=n) S T)
  have term (x : FirstLineGraph.Site n) :
      (if ThirdClipping.inc G x v then squareRaw E S T x else 0)=f (coordinates x):=by
    by_cases a:v∈G.verticesOf x
    · simp [ThirdClipping.inc,a,f,(eq x).mp a,squareRaw]
    · have ng : ¬gate (coordinates x):=fun h=>a ((eq x).mpr h)
      simp [ThirdClipping.inc,a,f,ng]
  have full (x : FirstLineGraph.Site n) (hx : x∉B.toFinset) : f (coordinates x)=0:=by
    have z : squareRaw E S T x=0 := by simpa [B,activeBase] using hx
    unfold f;split
    · exact z
    · rfl
  have image : Finset.univ.image (@coordinates n)=grid n:=by
    ext x;constructor
    · rintro hx;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hx;exact square_coords_mem p
    · intro hx;obtain ⟨p,rfl⟩:=coords_cover hx;exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  change (B.map (fun x=>if ThirdClipping.inc G x v then squareRaw E S T x else 0)).sum=((grid n).toList.map f).sum
  simp_rw [term]
  rw [←List.sum_toFinset _ (active_nodup E S T),←List.sum_toFinset _ (grid n).nodup_toList,Finset.toList_toFinset,←image,
    Finset.sum_image (coordinates_injective n).injOn]
  exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx=>full x hx)

end
end NoFourCircle.ThirdGraph
