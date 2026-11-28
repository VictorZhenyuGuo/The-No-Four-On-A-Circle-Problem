import NoFourOnACircleV3_2_CleanPartnerTemplate
import NoFourOnACircleV3_2_MovingTableWitness

/-! # All computed query axes at one clean root remain free -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy FrozenLine PopulationTransfer
open PaperScale FrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

private theorem same_normal {d p z u v : Site}
    (eq : ProbeGraph.axisOf p z=ProbeGraph.axisOf u v) (al : aligned d u v=true) :
    aligned d p z=true := by
  let m:=ProbeGraph.doubledMid u v
  let w : Site:=(m.1-d.2,m.2+d.1)
  have along:=of_decide_eq_true al
  have h : ProbeGraph.axisOf u v w := by
    unfold ProbeGraph.axisOf
    dsimp [w,m,ProbeGraph.doubledMid]
    change d.1*(v.2-u.2)=d.2*(v.1-u.1) at along
    linear_combination along
  have old : ProbeGraph.axisOf p z m :=eq ▸ProbeGraph.midpoint_on_axis u v
  have new : ProbeGraph.axisOf p z w :=eq ▸h
  apply decide_eq_true
  change d.1*(z.2-p.2)=d.2*(z.1-p.1)
  unfold ProbeGraph.axisOf at old new
  dsimp only [w] at new
  linear_combination new-old

private theorem from_tag {r n p q U V} {F : @Table r n p q U V} (t : Bool) (k : Slots p q U V)
    (x : carrier n p q U k.val) (hit : hasLabel t (F k) x) :
    x.val∈members (r:=demands n p q U V F k) (F k) := by
  cases t
  · apply List.mem_append_left;exact List.mem_map.mpr ⟨x,Option.mem_toList.mpr hit,rfl⟩
  · apply List.mem_append_right;exact List.mem_map.mpr ⟨x,Option.mem_toList.mpr hit,rfl⟩

/-- The two colours on any supporting line give room for only two positive
sites. If an old chord has the bisector of a query through p, the queried
site lies on that same supporting line. Cleanliness forces it into one of
these two slots, which would make p the other old endpoint. -/
theorem single_root_free {n p U V} (F : @Table (R n) n p p U V)
    (clean : CleanDemands (demands n p p U V F)) (newRoot : p∉desired (demands n p p U V F))
    (C : Finset Axis) (queries : ∀a∈C,query F a) :
    let r:=demands n p p U V F
    freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) C.toList := by
  let r:=demands n p p U V F
  intro _ w hw u hu along on
  obtain ⟨j,b,hb,rfl⟩:=newSlotMember r (prescribedEntry r) w hw
  obtain ⟨i,a,ha,rfl⟩:=slotMember r (prescribedEntry r) u hu
  have av : a.val∈points (F i).1:= List.mem_map.mpr ⟨a,Option.mem_toList.mpr ha,rfl⟩
  have bv : b.val∈points (F j).2:= List.mem_map.mpr ⟨b,Option.mem_toList.mpr hb,rfl⟩
  have one : j=i:=by
    by_contra ne
    exact clean.positiveMarks (Or.inr (Or.inl ⟨j,i,ne,b.val,List.mem_append_right _ bv,a.val,List.mem_append_left _ av,along⟩))
  subst j
  obtain ⟨x,z,who,_,src,eq⟩:=queries _ (Finset.mem_toList.mp on)
  obtain rfl : x=p :=who.elim id id
  obtain ⟨t,j,y,hy,rfl⟩:=sourced_label F src
  have ym:=from_tag t j y hy
  have pin : loc y.val∈desired r := (needed_iff r _ _).mpr ⟨j,y,ym,rfl⟩
  let d:=direction (R n) i.val.1
  have ap : aligned d x (loc a.val)=true:= by
    have g : aligned d (pivot x x U i.val) (loc a.val)=true :=(List.mem_filter.mp (List.mem_toFinset.mp a.prop)).2
    simpa only [pivot,ite_self] using g
  have bp : aligned d x (loc b.val)=true:= by
    have g : aligned d (pivot x x U i.val) (loc b.val)=true :=(List.mem_filter.mp (List.mem_toFinset.mp b.prop)).2
    simpa only [pivot,ite_self] using g
  have ba : aligned d (loc b.val) (loc a.val)=true:=(intercept_iff ..).mp (((intercept_iff ..).mpr bp).symm.trans ((intercept_iff ..).mpr ap))
  have onLine:=same_normal eq ba
  have in_i : y.val∈carrier n x x U i.val:=List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨(List.mem_filter.mp (List.mem_toFinset.mp y.prop)).1,by simpa only [pivot,ite_self] using onLine⟩)
  have same : j=i:=by by_contra ne;exact clean.freeIntersections j i ne y.val y.prop in_i pin
  subst j
  have present (v : GridPoint) (mem : v∈members (r:=r i) (F i)) : loc v∈desired r :=(needed_iff r _ _).mpr ⟨i,v,mem,rfl⟩
  have oldA:=present a.val (List.mem_append_left _ av)
  have oldB:=present b.val (List.mem_append_right _ bv)
  cases t
  · have ay:a=y:= Option.some.inj (ha.symm.trans hy)
    have ok : x=loc b.val:=ProbeGraph.opposite_unique ((ProbeGraph.axis_symmetric _ _).trans (ay ▸eq.trans (ProbeGraph.axis_symmetric _ _)))
    exact newRoot ((congrArg (fun s=>s∈desired r) ok).mpr oldB)
  · have by':b=y:=Option.some.inj (hb.symm.trans hy)
    have ok : x=loc a.val:=ProbeGraph.opposite_unique ((ProbeGraph.axis_symmetric _ _).trans (by' ▸eq))
    exact newRoot ((congrArg (fun s=>s∈desired r) ok).mpr oldA)

end
end NoFourCircle.ThirdLayer.MergedRootLines
